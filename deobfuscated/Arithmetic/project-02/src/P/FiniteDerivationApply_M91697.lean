module
public import P.ValueDerivationAdd_M94844

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.intermediate_field_criterion_3
open intermediate_number_field_condition_3

section Combination
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K]
  [IsScalarTower E C K]

theorem finite_derivation_apply {n : ℕ} (D : Fin n → Derivation E K K) (x : K) : (∑ i, D i) x = ∑ i, D i x := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K)) D Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using this

theorem exists_finite_derivation_tests [CharZero E] {σ : Type} [Finite σ] {ξ : σ → K}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (u : Derivation E K K) :
    ∃ (n : ℕ) (f : Fin n → K) (u' : Fin n → Derivation E C C), ∀ ũ : Fin n → Derivation E K K,
      (∀ i c, ũ i (algebraMap C K c) = algebraMap C K (u' i c)) →
        ∀ c : C, (u - ∑ i, f i • ũ i) (algebraMap C K c) = 0 := by
  classical
  obtain ⟨n, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := C) hξ
  choose u' hu' using fun i => IntegralExtensions_2.exists_derivation_of_algebraic_independent (K := C) hy.1 fun j => if i = j then (1 : C) else 0
  refine ⟨n, fun i => u (algebraMap C K (y i)), u', fun ũ h_arg_4366 c => ?_⟩
  have hlo_117 : ∀ s ∈ Set.range y, ((u - ∑ i, u (algebraMap C K (y i)) • ũ i).compAlgebraMap C) s = 0 := by
    rintro _ ⟨j, rfl⟩
    rw [Derivation.compAlgebraMap_apply, Derivation.sub_apply, finite_derivation_apply]
    simp only [Derivation.smul_apply, h_arg_4366, hu', smul_eq_mul, apply_ite (algebraMap C K), map_one, map_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  haveI := hy.isAlgebraic_field
  have := IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin _ hlo_117 (Algebra.IsAlgebraic.isAlgebraic c)
  rwa [Derivation.compAlgebraMap_apply] at this

end Combination

section Descent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem derivation_coordinates_injective [CharZero E] (hSp : ω.IntegralSubsetMonomials) (h : ω.projective_chart_condition_1 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    Function.Injective (derivation_coordinates_1 (E := E) ω o ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hl := hSp K o ξ h (D.restrictScalars k) fun a => congrFun hD a
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range ξ) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin E (Set.range ξ)))

theorem derivation_coordinate_compatibility {m : ℕ} (D : Derivation E K K) (f : Fin m → K) (ũ : Fin m → Derivation E K K)
    (ν : Derivation E K K) (s : Fin m → Derivation E K K) (h_loc_9762 : Derivation E K K) (a : Fin ω.g)
    (ha : ∀ i, D (derivation_coordinates_1 ω o ξ (ũ i) a) = derivation_coordinates_1 ω o ξ (s i) a)
    (hν : D (derivation_coordinates_1 ω o ξ ν a) = derivation_coordinates_1 ω o ξ h_loc_9762 a) :
    D (derivation_coordinates_1 ω o ξ (∑ i, f i • ũ i + ν) a) =
      derivation_coordinates_1 ω o ξ (∑ i, D (f i) • ũ i + ∑ i, f i • s i + h_loc_9762) a := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ha, hν, Finset.sum_add_distrib]
  simp only [mul_comm]
  ring

variable [CharZero E] {C : IntermediateField E K}
  (hN : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
  {p : ℕ} {lam : Fin p → Fin ω.g → E}
  (homogeneous_pred : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
    ∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ∧ derivation_coordinates_1 ω o ξ D = t)
  {w' : Derivation E C C → Fin p → C} {n : ℕ} (hn : 0 < n)
  (hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
    ∀ i, algebraMap C K (w' D' i) = n • ∑ a, lam i a • ω.value_1 a o ξ D)
include hN

theorem derivation_coordinates_base_change {D : Derivation E K K} {D' : Derivation E C C}
    (hD : ∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) (hst : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D) :
    D' = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply (algebraMap C K).injective
  rw [← hD, map_zero]
  exact (hN D).1 hst _ f.2

include homogeneous_pred hn hrel

theorem derivation_eq_zero_of_vanish (hSp : ω.IntegralSubsetMonomials) (h : ω.projective_chart_condition_1 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hw : w' D' = 0) : D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) D'
  have h0 : ∀ i, ∑ a, lam i a • ω.value_1 a o ξ D = 0 := fun i => by
    have := hrel D D' hD i
    rw [hw, Pi.zero_apply, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (Nat.pos_iff_ne_zero.1 hn)
  obtain ⟨padic_field_derivation, hD0, h_arg_10723⟩ := homogeneous_pred _ h0
  have : padic_field_derivation = D := derivation_coordinates_injective hSp h hξ (h_arg_10723.trans rfl)
  subst this
  exact derivation_coordinates_base_change hN hD hD0

theorem derivation_eq_zero_of_coordinates (hSp : ω.IntegralSubsetMonomials) (hC : ω.Closed_1) (h : ω.projective_chart_condition_1 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hst : derivation_coordinate_condition_1 w' D') :
    D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) D'
  refine derivation_coordinates_base_change hN hD fun u => ?_
  obtain ⟨m, f, u', h_mem_1416⟩ := exists_finite_derivation_tests (C := C) hξ u
  choose ũ h_arg_4366 using fun i => IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) (u' i)
  have hν := h_mem_1416 ũ h_arg_4366
  have h_lt_461 : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) (u - ∑ i, f i • ũ i) :=
    (hN _).2 fun x hx => hν ⟨x, hx⟩
  have hs : ∀ i, ∃ s : Derivation E K K, (fun a => D (derivation_coordinates_1 ω o ξ (ũ i) a)) = derivation_coordinates_1 ω o ξ s := by
    intro i
    obtain ⟨s', hs'⟩ := hst (u' i)
    obtain ⟨s, hs⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) s'
    have hδ : ∀ l, ∑ a, lam l a • (D (ω.value_1 a o ξ (ũ i)) - ω.value_1 a o ξ s) = 0 := by
      intro l
      have h1 := hrel (ũ i) (u' i) (h_arg_4366 i) l
      have h2 := hrel s s' hs l
      have h3 : D (algebraMap C K (w' (u' i) l)) = algebraMap C K (w' s' l) := by
        rw [hD, ← congrFun hs' l]
      rw [h1, h2, map_nsmul, map_sum] at h3
      simp only [Derivation.map_smul] at h3
      rw [← sub_eq_zero, ← smul_sub, ← Finset.sum_sub_distrib] at h3
      simp only [← smul_sub] at h3
      exact (smul_eq_zero.1 h3).resolve_left (Nat.pos_iff_ne_zero.1 hn)
    obtain ⟨d, -, hde⟩ := homogeneous_pred _ hδ
    refine ⟨s + d, funext fun a => ?_⟩
    rw [map_add, Pi.add_apply, hde, derivation_coordinates_apply, derivation_coordinates_apply]
    ring
  choose s hs using hs
  obtain ⟨h_loc_9762, h_le_951⟩ := (derivation_stability_iff hC h).1 h_lt_461 D
  have hu : u = ∑ i, f i • ũ i + (u - ∑ i, f i • ũ i) := (add_sub_cancel _ _).symm
  refine ⟨∑ i, D (f i) • ũ i + ∑ i, f i • s i + h_loc_9762, funext fun a => ?_⟩
  have ha : ∀ i, D (derivation_coordinates_1 ω o ξ (ũ i) a) = derivation_coordinates_1 ω o ξ (s i) a := fun i => congrFun (hs i) a
  have h_le_5633 := congrFun h_le_951 a
  conv_lhs => rw [hu]
  exact derivation_coordinate_compatibility D f ũ _ s h_loc_9762 a ha h_le_5633

end Descent

end Corollaries_1.LogCotangent_1.intermediate_field_criterion_3
