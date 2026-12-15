module
public import P.Value_M53349
public import P.AevalSpecializedLaw_M04989
public import P.LogHeightBaseChange_M80894
public import P.LogHeightAlgebraMapEqFinrankMul_M56825
public import P.BoundedOfLift_M01087
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.compatibility_condition_2
open NumberField Height Module MvPolynomial

def bounded_variable_type (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (bounded_variable_type r d) := by unfold bounded_variable_type; infer_instance

def bounded_variable_type.homogeneous_exponent {r d : ℕ} (e : bounded_variable_type r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem card_bounded_variables_le (r d : ℕ) : Fintype.card (bounded_variable_type r d) ≤ (d + 1) ^ (r + 1) := by
  unfold bounded_variable_type
  exact (Fintype.card_subtype_le _).trans (by simp)

def homogeneous_polynomial_of_coeffs {F : Type} [Field F] {r d : ℕ} (w : bounded_variable_type r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.homogeneous_exponent (w e)

section h_arg_9794
variable {F : Type} [Field F] {r d : ℕ}

theorem aeval_homogeneous_polynomial_of_coeffs {E : Type} [Field E] [Algebra F E] (w : bounded_variable_type r d → F) (x : Fin (r + 1) → E) :
    aeval x (homogeneous_polynomial_of_coeffs w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [homogeneous_polynomial_of_coeffs, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem bounded_variable_type.homogeneous_exponent_degree (e : bounded_variable_type r d) : e.homogeneous_exponent.degree = d := by
  show ∑ i ∈ e.homogeneous_exponent.support, e.homogeneous_exponent i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem bounded_variable_type.homogeneous_exponent_injective : Function.Injective (bounded_variable_type.homogeneous_exponent (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [bounded_variable_type.homogeneous_exponent] using this

theorem is_homogeneous_of_coeffs (w : bounded_variable_type r d → F) : (homogeneous_polynomial_of_coeffs w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.homogeneous_exponent_degree

theorem log_height_coeff_le_sum [NumberField F] (w : bounded_variable_type r d → F) :
    ∑ α ∈ (homogeneous_polynomial_of_coeffs w).support, logHeight₁ ((homogeneous_polynomial_of_coeffs w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := bounded_variable_type.homogeneous_exponent_injective (r := r) (d := d)
  have hcoeff : ∀ e, (homogeneous_polynomial_of_coeffs w).coeff e.homogeneous_exponent = w e := by
    intro e
    simp only [homogeneous_polynomial_of_coeffs, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ lie_bracket_eq_zero_of_ne => if_neg (fun h => lie_bracket_eq_zero_of_ne (hinj h))) (by simp)]
    simp
  have hsupp : (homogeneous_polynomial_of_coeffs w).support ⊆ Finset.univ.image (bounded_variable_type.homogeneous_exponent (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [homogeneous_polynomial_of_coeffs, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (homogeneous_polynomial_of_coeffs w).support, logHeight₁ ((homogeneous_polynomial_of_coeffs w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (bounded_variable_type.homogeneous_exponent (r := r) (d := d)),
          logHeight₁ ((homogeneous_polynomial_of_coeffs w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end h_arg_9794


theorem homogeneous_polynomial_eq_of_coeffs {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = homogeneous_polynomial_of_coeffs fun e : bounded_variable_type r d => p.coeff e.homogeneous_exponent := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [homogeneous_polynomial_of_coeffs, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : bounded_variable_type r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.homogeneous_exponent = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ lie_bracket_eq_zero_of_ne => if_neg fun h =>
      lie_bracket_eq_zero_of_ne (bounded_variable_type.homogeneous_exponent_injective (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.homogeneous_exponent_degree

theorem homogeneous_component_map_1 {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem vanishes_iff_of_span_eq {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def homogeneous_polynomial_linear_map (K : Type) [Field K] (r d : ℕ) :
    (bounded_variable_type r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.homogeneous_exponent).comp (LinearMap.proj e)

theorem coordinate_form_eq_homogeneous_polynomial {K : Type} [Field K] {r d : ℕ} (u : bounded_variable_type r d → K) :
    homogeneous_polynomial_linear_map K r d u = homogeneous_polynomial_of_coeffs u := by
  simp [homogeneous_polynomial_linear_map, homogeneous_polynomial_of_coeffs]

theorem log_height_embedding_mul_finrank {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := log_height_base_change_1 x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem normal_level_iteration_bound {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (h_loc_15469 : w_arith.V.EffectiveForm_1.Bounded_1 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, Sized_1 g θ (σ i))
    (h_loc_11455 : ∀ j l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → bounded_variable_type r d → F), s ≤ Fintype.card (bounded_variable_type r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (specialize_second_block (σ i) (law j) fun l => f (y l))) = 0) ∧
      ∀ i e, logHeight₁ (w i e) ≤
        s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F := by
  classical
  letI : Algebra k F' := ((algebraMap F F').comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K : IntermediateField F E := IntermediateField.normalClosure F F' E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, IsScalarTower.algebraMap_apply k F K]
    rfl
  have hτ : ∀ f : F' →ₐ[F] E, ∃ τ : F' →ₐ[F] K, ∀ a, algebraMap K E (τ a) = f a := fun f =>
    ⟨f.codRestrict K.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure f ⟨a, rfl⟩), fun a => rfl⟩
  let v : (F' →ₐ[F] K) × ι' × Fin n → bounded_variable_type r d → K :=
    fun a e => (specialize_second_block (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.homogeneous_exponent
  have wed_100 : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((specialize_second_block (σ i) (law j) y).coeff e.homogeneous_exponent) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.homogeneous_exponent) (map_specialized_law (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have h_loc_9197 : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [wed_100, wed_100]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with h_le_7456
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have h_loc_18421 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have height_bihomogeneous_le := bounded_polynomial_relation_1 hμ h_loc_15469 hθ (hσ i) (h_loc_11455 j) y b hb
      (fun e : bounded_variable_type r d => e.homogeneous_exponent)
    have heq := log_height_embedding_mul_finrank τ
      (fun e : bounded_variable_type r d => (specialize_second_block (σ i) (law j) y).coeff e.homogeneous_exponent)
    have h_loc_24996 : v (τ, i, j) = fun e => τ ((specialize_second_block (σ i) (law j) y).coeff e.homogeneous_exponent) := funext (wed_100 τ i j)
    rw [h_loc_24996, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left height_bihomogeneous_le (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, hlo_136, hw⟩ := galois_family_height_bound (F := F) (L := K) v h_loc_9197 _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (bounded_variable_type r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (homogeneous_polynomial_linear_map K r d)
    have hφ : ∀ u, φ u = aeval x (homogeneous_polynomial_of_coeffs u) := fun u => by
      simp [φ, coordinate_form_eq_homogeneous_polynomial]
    have com_102 : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (specialize_second_block (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := map_specialized_law (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, homogeneous_component_map_1, aeval_map_algebraMap, homogeneous_polynomial_eq_of_coeffs]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, aeval_homogeneous_polynomial_of_coeffs]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [vanishes_iff_of_span_eq φ hlo_136]
    constructor
    · intro h f i j
      obtain ⟨τ, h_loc_12027⟩ := hτ f
      have := h (τ, i, j)
      rw [com_102] at this
      simpa only [h_loc_12027] using this
    · rintro h ⟨τ, i, j⟩
      rw [com_102]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have h_ne_zero_467 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have h_loc_6517 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [h_ne_zero_467, h_le_7456, h_loc_6517]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) h_loc_18421

end Corollaries_1.LogCotangent_1.compatibility_condition_2
