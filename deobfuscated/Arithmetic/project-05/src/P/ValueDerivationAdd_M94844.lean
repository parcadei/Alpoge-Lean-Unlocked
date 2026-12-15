module
public import P.IntermediateFieldCondition_M54019
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial

namespace intermediate_number_field_condition_3

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def derivation_coordinates_1 : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.value_1 a o ξ D
  map_add' D D' := by
    funext a
    simp [HomogeneousCoefficientSystem.value_1, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [HomogeneousCoefficientSystem.value_1, Finset.mul_sum, mul_left_comm]

theorem derivation_coordinates_apply (D : Derivation E K K) (a : Fin ω.g) : derivation_coordinates_1 ω o ξ D a = ω.value_1 a o ξ D := rfl

variable {ω o ξ}

theorem etale_solution_composition (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value_1 a o ξ ⇑(D - D') = ω.value_1 a o ξ D - ω.value_1 a o ξ D' :=
  congrFun (map_sub (derivation_coordinates_1 (E := E) ω o ξ) D D') a

theorem value_derivation_add (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value_1 a o ξ ⇑(D + D') = ω.value_1 a o ξ D + ω.value_1 a o ξ D' :=
  congrFun (map_add (derivation_coordinates_1 (E := E) ω o ξ) D D') a

theorem value_lie_bracket (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.value_1 a o ξ u) - u (ω.value_1 a o ξ t) = ω.value_1 a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem exists_derivation_coordinates_derivative (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (derivation_coordinates_1 ω o ξ u a)) = derivation_coordinates_1 ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (derivation_coordinates_1 ω o ξ D a)) = derivation_coordinates_1 ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := value_lie_bracket hC h D u a
  have h2 := congrFun hs a
  simp only [derivation_coordinates_apply] at h1 h2 ⊢
  rw [etale_solution_composition, ← h1, ← h2]
  ring

theorem derivation_stability_iff (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ) {D : Derivation E K K} :
    derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (derivation_coordinates_1 ω o ξ D a)) = derivation_coordinates_1 ω o ξ s :=
  ⟨fun hD t => exists_derivation_coordinates_derivative hC h (hD t), fun hD u => exists_derivation_coordinates_derivative hC h (hD u)⟩

theorem derivation_coordinate_condition_derivative (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ) {D u s : Derivation E K K}
    (hD : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D) (hu : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) u)
    (hs : (fun a => D (derivation_coordinates_1 ω o ξ u a)) = derivation_coordinates_1 ω o ξ s) : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) s := by
  rw [derivation_stability_iff hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + mul_vec_eq_zero_of_det_ne_zero, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have spe_100 := congrFun h3 a
  have eval_sum_smul_basis := congrFun hs a
  simp only [derivation_coordinates_apply] at e1 e2 spe_100 eval_sum_smul_basis ⊢
  rw [value_derivation_add, ← eval_sum_smul_basis, ← e2, ← e1, ← spe_100, Derivation.commutator_apply]
  ring

def closed_chart_derivations (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem deriv_mem_of_basis_constants (he : ∀ s, e s ∈ V) (hlo_136 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [hlo_136 x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem derivation_basis_entry_eq_zero (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hlo_136 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [hlo_136 _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem exists_scalar_preimage [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem scalar_tower_dimension_comparison [CharZero E] (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, hlo_136⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range (derivation_coordinates_1 (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine derivation_basis_entry_eq_zero he hδ hlo_136 D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := deriv_mem_of_basis_constants he hlo_136 D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine IntegralExtensions_2.is_algebraic_of_derivations_zero fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem adjoin_range_eq_top_of_base_change (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem relative_derivation_span_criterion [CharZero k] (h_loc_24907 : derivation_vanishes) (hρ : Homogeneous_1 ρ) (hC : ω.Closed_1) [IsAlgClosed E]
    (h : ω.projective_chart_condition_1 o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (h_le_3171 : ∀ f, (∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    derivation_image_spanned_over_base (derivation_coordinates_1 (E := E) ω o ξ) (derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (closed_chart_derivations hC h).map (derivation_coordinates_1 (E := E) ω o ξ) := ⟨_, rfl⟩
  have h_iff_27 : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ∧ derivation_coordinates_1 ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_iff_27 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_iff_27 _).2 ⟨s, derivation_coordinate_condition_derivative hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, hlo_136⟩ := IntegralExtensions_2.exists_laurent_spanning_family W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    h_le_3171 _ fun D hD => derivation_basis_entry_eq_zero he hδ hlo_136 D (hstab D hD) s a
  have h_loc_5765 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨IsHypersurfacePresentation, h_loc_9617⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) D'
    obtain ⟨coordinate_level, h_loc_18885⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have h_loc_12211 : ∀ a, D' (coordinate_level a) = -μ a := by
      intro a
      rw [h_loc_18885, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_loc_15940 : ∀ x ∈ W, ∑ a, algebraMap C K (coordinate_level a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (hlo_136 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_loc_18885, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (coordinate_level a) * ω.value_1 a o ξ IsHypersurfacePresentation := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.value_1 a o ξ v := by
      intro v
      obtain ⟨prime_power_residue_family, h_le_3177⟩ : ∃ prime_power_residue_family : Derivation E K K, ⇑prime_power_residue_family = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have h_loc_10226 : ∀ f ∈ C, prime_power_residue_family f = 0 := fun f hf => by
        rw [h_le_3177]
        exact v.map_algebraMap ⟨f, hf⟩
      have h_le_8635 : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) prime_power_residue_family := (hN prime_power_residue_family).2 h_loc_10226
      have h_loc_19016 : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) ⁅prime_power_residue_family, IsHypersurfacePresentation⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_loc_10226 f hf, map_zero, sub_zero]
        have : IsHypersurfacePresentation f = algebraMap C K (D' ⟨f, hf⟩) := h_loc_9617 ⟨f, hf⟩
        rw [this]
        exact h_loc_10226 _ (SetLike.coe_mem _)
      have hw1 := h_loc_15940 _ ((h_iff_27 _).2 ⟨prime_power_residue_family, h_le_8635, rfl⟩)
      have exists_norm_reduction := h_loc_15940 _ ((h_iff_27 _).2 ⟨_, h_loc_19016, rfl⟩)
      simp only [derivation_coordinates_apply] at hw1 exists_norm_reduction
      have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, v (algebraMap C K (coordinate_level a) * ω.value_1 a o ξ IsHypersurfacePresentation) =
          IsHypersurfacePresentation (algebraMap C K (coordinate_level a) * ω.value_1 a o ξ prime_power_residue_family) + μ a • ω.value_1 a o ξ prime_power_residue_family +
            algebraMap C K (coordinate_level a) * ω.value_1 a o ξ ⇑(⁅prime_power_residue_family, IsHypersurfacePresentation⁆ : Derivation E K K) := by
        intro a
        have hc := value_lie_bracket hC h prime_power_residue_family IsHypersurfacePresentation a
        have hl : IsHypersurfacePresentation (algebraMap C K (coordinate_level a)) = -algebraMap C K (μ a) := by rw [h_loc_9617, h_loc_12211, map_neg]
        rw [h_le_3177] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have com_102 : ∀ a, ω.value_1 a o ξ prime_power_residue_family = ω.value_1 a o ξ v := fun a => by rw [h_le_3177]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => exists_ad_nilpotent_eigenvector_of_row_pairings a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, exists_norm_reduction, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [com_102]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := h_loc_24907 k r ι ρ hρ ω C K o ξ h (adjoin_range_eq_top_of_base_change C hξ) s0 μ key
    obtain ⟨D, hD, h_loc_18705⟩ := (h_iff_27 _).1 (he t)
    obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext wed_100
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.value_1 a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have lie_bracket_eq_zero_of_ne : ∀ a, ω.value_1 a o ξ D = e t a := fun a => congrFun h_loc_18705 a
      simp only [lie_bracket_eq_zero_of_ne, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' lie_bracket_eq_zero_of_ne using fun s a => exists_scalar_preimage (C := C)
    (IntegralExtensions_2.is_algebraic_of_derivations_zero (K := C) fun D' => h_loc_5765 D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, lie_bracket_eq_zero_of_ne]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := hlo_136 _ ((h_iff_27 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (h_iff_27 t).1 (hle ht)

end Main

end intermediate_number_field_condition_3

theorem intermediate_number_field_condition_holds_2 : intermediate_number_field_condition_3 := by
  intro h_loc_24907 k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, h_le_3171⟩ := intermediate_number_field_condition_3.scalar_tower_dimension_comparison (E := E) hC h
  exact ⟨intermediate_number_field_condition_3.relative_derivation_span_criterion h_loc_24907 hρ hC h hξ C hN h_le_3171, C, hN, h_le_3171⟩

end Corollaries_1.LogCotangent_1
