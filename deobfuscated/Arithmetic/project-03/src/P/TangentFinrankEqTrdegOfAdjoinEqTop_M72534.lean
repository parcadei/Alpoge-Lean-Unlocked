module
public import P.Bounded_M51105
public import P.AevalPreservesCongruence_M42019

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
namespace PolynomialHom

open w_arith.V.EffectiveForm_1 w_arith.PolynomialHomogenization
open scoped Nat

section Weighted
variable {σ k : Type*} [Field k]

def weighted_polynomial_hom (w : ℕ) : Polynomial (MvPolynomial σ k) →+* MvPolynomial (Option σ) k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename some).toRingHom (MvPolynomial.X none ^ w)

theorem weighted_polynomial_hom_eq_sum (w : ℕ) (P : Polynomial (MvPolynomial σ k)) :
    weighted_polynomial_hom w P = ∑ i ∈ P.support,
        MvPolynomial.rename some (P.coeff i) * MvPolynomial.X none ^ (w * i) := by
  simp [weighted_polynomial_hom, Polynomial.eval₂_eq_sum, Polynomial.sum_def, pow_mul]

theorem coeff_weighted_polynomial_hom {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ) (m : σ →₀
    ℕ) :
    (weighted_polynomial_hom w P).coeff (m.mapDomain some + Finsupp.single none (w * j)) = (P.coeff j).coeff m :=
        by
  classical
  have hnone : ∀ u : σ →₀ ℕ, u.mapDomain some none = 0 := fun u =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [weighted_polynomial_hom_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_add_self, ↓reduceIte]
    rw [add_tsub_cancel_right,
      MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]
  · intro i _ hij
    split_ifs with hle
    · apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h1 := congrArg (fun d : Option σ →₀ ℕ => d none) hu
      have h2 := hle none
      simp [hnone] at h1 h2
      exact absurd (Nat.eq_of_mul_eq_mul_left hw (by omega)) hij
    · rfl
  · intro hj
    rw [Polynomial.notMem_support_iff.1 hj]
    simp

theorem coeff_degree_add_weight_le {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ)
    (hj : P.coeff j ≠ 0) : (P.coeff j).totalDegree + w * j ≤ (weighted_polynomial_hom w P).totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (P.coeff j).support
    (MvPolynomial.support_nonempty.2 hj) (fun s => s.sum fun _ e => e)
  have hmem : m.mapDomain some + Finsupp.single none (w * j) ∈ (weighted_polynomial_hom w P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_weighted_polynomial_hom hw]
    exact MvPolynomial.mem_support_iff.1 hm
  have := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  rw [MvPolynomial.totalDegree, hmax]
  exact this

theorem weighted_polynomial_hom_ne_zero {w : ℕ} (hw : 0 < w) {P : Polynomial (MvPolynomial σ k)} {j : ℕ} (hj :
    P.coeff j = 1) :
    weighted_polynomial_hom w P ≠ 0 := by
  intro h
  have := coeff_weighted_polynomial_hom hw P j 0
  rw [h, hj] at this
  simp at this

theorem total_degree_weighted_polynomial_hom_le {w c : ℕ} (P : Polynomial (MvPolynomial σ k))
    (h : ∀ i ≤ P.natDegree,
        (P.coeff i).totalDegree + w * i ≤ c) : (weighted_polynomial_hom w P).totalDegree ≤ c := by
  rw [weighted_polynomial_hom_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (MvPolynomial.totalDegree_rename_le _ _)
    ?_).trans (h i (Polynomial.le_natDegree_of_mem_supp i hi)))
  rw [MvPolynomial.totalDegree_X_pow]

theorem factor_coeff_total_degree_le {w : ℕ} (hw : 0 < w) {A B P : Polynomial (MvPolynomial σ k)} (hA :
    A.Monic)
    (hB : B.Monic) (hAB : A * B = P)
    (hP : ∀ i ≤ P.natDegree, (P.coeff i).totalDegree + w * i ≤ w * P.natDegree) (j : ℕ) :
    (A.coeff j).totalDegree ≤ w * A.natDegree := by
  have h_ne_zero_861 := weighted_polynomial_hom_ne_zero (w := w) hw hA.coeff_natDegree
  have hB0 := weighted_polynomial_hom_ne_zero (w := w) hw hB.coeff_natDegree
  have h_loc_3500 := coeff_degree_add_weight_le hw A _ (by rw [hA.coeff_natDegree]; exact one_ne_zero)
  have h_loc_5694 := coeff_degree_add_weight_le hw B _ (by rw [hB.coeff_natDegree]; exact one_ne_zero)
  rw [hA.coeff_natDegree, MvPolynomial.totalDegree_one] at h_loc_3500
  rw [hB.coeff_natDegree, MvPolynomial.totalDegree_one] at h_loc_5694
  have h_loc_14659 := total_degree_weighted_polynomial_hom_le (w := w) P hP
  rw [← hAB, map_mul, MvPolynomial.totalDegree_mul_of_isDomain h_ne_zero_861 hB0, hA.natDegree_mul hB] at h_loc_14659
  have h_loc_504 : (weighted_polynomial_hom w A).totalDegree ≤ w * A.natDegree := by nlinarith
  by_cases hj : A.coeff j = 0
  · rw [hj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) ((coeff_degree_add_weight_le hw A j hj).trans h_loc_504)

end Weighted

section subfield_valuation_condition_1
variable {R : Type*} [CommRing R] [IsDomain R]

theorem exists_monic_irreducible_relation {P : Polynomial R} (hP : P.Monic) (h : ¬Irreducible P) :
    ∃ A B : Polynomial R, A.Monic ∧ B.Monic ∧ A * B = P ∧
      ((0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) := by
  rw [hP.irreducible_iff_natDegree] at h
  push Not at h
  by_cases h1 : P = 1
  · exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by rw [h1, mul_one], Or.inr (by simp)⟩
  · obtain ⟨A, B, hA, hB, hAB, h_ne_zero_861, hB0⟩ := h h1
    exact ⟨A, B, hA, hB, hAB, Or.inl ⟨Nat.pos_of_ne_zero h_ne_zero_861, Nat.pos_of_ne_zero hB0⟩⟩

theorem not_irreducible_of_degree_split {P A B : Polynomial R} (hA : A.Monic) (hB : B.Monic) (hAB : A *
    B = P)
    (h : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) : ¬Irreducible P := by
  have hP : P.Monic := hAB ▸ hA.mul hB
  rw [hP.irreducible_iff_natDegree]
  rintro ⟨h1, h2⟩
  rcases h with ⟨ha, hb⟩ | h
  · rcases h2 A B hA hB hAB with h | h <;> omega
  · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hP (by rw [← hAB, hA.natDegree_mul hB, h]))

end subfield_valuation_condition_1

section DifferentialCoordinateSystem
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ}

def mono (e : σ → Fin (D + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (e s : ℕ)

omit [DecidableEq σ] in
theorem mono_injective : Function.Injective (mono : (σ → Fin (D + 1)) → σ →₀ ℕ) := fun e e' h =>
  funext fun s => Fin.ext (by simpa [mono] using congrArg (fun d : σ →₀ ℕ => d s) h)

theorem sum_monomial_coeff_eq_of_degree_le {T : Type*} [CommRing T] (P : MvPolynomial σ T) (hP : P.totalDegree ≤ D) :
    ∑ e : σ → Fin (D + 1), MvPolynomial.monomial (mono e) (P.coeff (mono e)) = P := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∀ s, m s ≤ D
  · have h_loc_1208 : mono (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1))) = m := by
      ext s; simp [mono]
    rw [Finset.sum_eq_single (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1)))]
    · rw [h_loc_1208]; simp
    · intro e _ he
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (mono_injective (h.trans h_loc_1208.symm)) he
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    obtain ⟨s, hs⟩ := hm
    have h0 : P.coeff m = 0 := by
      by_contra h
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
      have h2 : m s ≤ m.sum fun _ e => e := by
        by_cases eval2_smul_of_is_homogeneous : s ∈ m.support
        · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) eval2_smul_of_is_homogeneous
        · rw [Finsupp.notMem_support_iff.1 eval2_smul_of_is_homogeneous]; exact Nat.zero_le _
      omega
    rw [h0]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with h <;> simp [h, h0]

def tangent_finrank_eq_trdeg_of_adjoin_eq_top {T : Type*} [CommRing T] (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → T) :
    Polynomial (MvPolynomial σ T) :=
  Polynomial.X ^ d + ∑ j : Fin d,
    Polynomial.C (∑ e : σ → Fin (D + 1),
        MvPolynomial.monomial (mono e) (c j e)) * Polynomial.X ^ (j : ℕ)

theorem map_polynomial_eq_prod_linear {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (d : ℕ)
    (c : Fin d → (σ → Fin (D + 1)) → T) :
    (tangent_finrank_eq_trdeg_of_adjoin_eq_top d c).map (MvPolynomial.map f) = tangent_finrank_eq_trdeg_of_adjoin_eq_top d fun j e => f (c j e) := by
  simp [tangent_finrank_eq_trdeg_of_adjoin_eq_top, Polynomial.map_sum, MvPolynomial.map_monomial]

theorem monic_and_nat_degree_1 {T : Type*} [CommRing T] [Nontrivial T] (d : ℕ) (c : Fin d → (σ → Fin (D +
    1)) → T) :
    (tangent_finrank_eq_trdeg_of_adjoin_eq_top d c).Monic ∧ (tangent_finrank_eq_trdeg_of_adjoin_eq_top d c).natDegree = d := by
  have hlt := Polynomial.degree_sum_fin_lt fun j : Fin d => ∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (c j e)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem specialization_of_transcendental {T : Type*} [CommRing T] {A : Polynomial (MvPolynomial σ T)} (hA : A.Monic)
    (hD : ∀ j, (A.coeff j).totalDegree ≤ D) :
    A = tangent_finrank_eq_trdeg_of_adjoin_eq_top (D := D) A.natDegree fun j e => (A.coeff j).coeff (mono e) := by
  conv_lhs => rw [hA.as_sum]
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top, Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (∑ e : σ → Fin (D + 1),
    MvPolynomial.monomial (mono e) ((A.coeff j).coeff (mono e))) * Polynomial.X ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_monomial_coeff_eq_of_degree_le _ (hD j)]

end DifferentialCoordinateSystem

abbrev spec (σ : Type*) {k : Type*} [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+*
    MvPolynomial σ k :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C ω) (MvPolynomial.X : σ →
      MvPolynomial σ k)).toRingHom

section System
variable (σ : Type) [Fintype σ] [DecidableEq σ] (D a b : ℕ)

abbrev polynomial_coordinate_space_1 : Type := Option ((Fin a × (σ → Fin (D + 1))) ⊕ (Fin b × (σ → Fin (D + 1))))

def universal_coordinate_polynomial : Polynomial (MvPolynomial σ (MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ)) :=
  tangent_finrank_eq_trdeg_of_adjoin_eq_top a fun j e => MvPolynomial.X (some (Sum.inl (j, e)))

def coordinate_polynomial_in_right_variables : Polynomial (MvPolynomial σ (MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ)) :=
  tangent_finrank_eq_trdeg_of_adjoin_eq_top b fun j e => MvPolynomial.X (some (Sum.inr (j, e)))

variable {σ D a b}

abbrev coordinate_substitution_hom : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ (MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ) :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C (MvPolynomial.X none))
      MvPolynomial.X).toRingHom

def local_derivation_defect (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Polynomial (MvPolynomial σ (MvPolynomial
    (polynomial_coordinate_space_1 σ D a b) ℤ)) :=
  W.map coordinate_substitution_hom - universal_coordinate_polynomial σ D a b * coordinate_polynomial_in_right_variables σ D a b

def nested_polynomial_support (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Finset (Σ _ : ℕ, σ →₀ ℕ) :=
  let Δ := local_derivation_defect (D := D) (a := a) (b := b) W
  Δ.support.sigma fun i => (Δ.coeff i).support

def eqns (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    Option (nested_polynomial_support (D := D) (a := a) (b := b) W) → MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ
  | none => Polynomial.aeval (MvPolynomial.X none) Φ
  | some x => ((local_derivation_defect W).coeff x.1.1).coeff x.1.2

theorem aeval_eqns_zero_iff {L : Type*} [CommRing L] (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial
    (Option σ) ℤ))
    (y : polynomial_coordinate_space_1 σ D a b → L) :
    (∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0) ↔ Polynomial.aeval (y none) Φ = 0 ∧
      W.map (spec σ (y none)) = tangent_finrank_eq_trdeg_of_adjoin_eq_top a (fun j e => y (some (Sum.inl (j, e)))) *
        tangent_finrank_eq_trdeg_of_adjoin_eq_top b (fun j e => y (some (Sum.inr (j, e)))) := by
  classical
  set P := tangent_finrank_eq_trdeg_of_adjoin_eq_top (D := D) a (fun j e => y (some (Sum.inl (j, e)))) *
    tangent_finrank_eq_trdeg_of_adjoin_eq_top (D := D) b (fun j e => y (some (Sum.inr (j, e))))
  have is_unit_of_matrix_base_change : (local_derivation_defect (D := D) (a := a) (b := b) W).map (MvPolynomial.map (MvPolynomial.aeval
      y).toRingHom) =
      W.map (spec σ (y none)) - P := by
    have e : (MvPolynomial.map (MvPolynomial.aeval y).toRingHom).comp coordinate_substitution_hom = spec σ (y none) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun o => by cases o <;> simp)
    rw [local_derivation_defect, Polynomial.map_sub, Polynomial.map_mul, universal_coordinate_polynomial, coordinate_polynomial_in_right_variables, map_polynomial_eq_prod_linear, map_polynomial_eq_prod_linear,
      Polynomial.map_map, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, P]
  have h_loc_16179 : ∀ i m,
      MvPolynomial.aeval y (((local_derivation_defect (D := D) (a := a) (b := b) W).coeff i).coeff m) =
      ((W.map (spec σ (y none)) - P).coeff i).coeff m := by
    intro i m
    rw [← is_unit_of_matrix_base_change, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hΦ : MvPolynomial.aeval y (eqns (D := D) (a := a) (b := b) Φ W none) = Polynomial.aeval (y
      none) Φ := by
    change MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X none) Φ) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  constructor
  · intro h
    refine ⟨hΦ ▸ h none, ?_⟩
    rw [← sub_eq_zero]
    ext i m
    suffices MvPolynomial.aeval y (((local_derivation_defect (D := D) (a := a) (b := b) W).coeff i).coeff m) = 0 by
      rw [h_loc_16179] at this; simpa using this
    by_cases hx : (⟨i, m⟩ : Σ _ : ℕ, σ →₀ ℕ) ∈ nested_polynomial_support (D := D) (a := a) (b := b) W
    · exact h (some ⟨_, hx⟩)
    · have h0 : ((local_derivation_defect (D := D) (a := a) (b := b) W).coeff i).coeff m = 0 := by
        by_contra eva_108
        apply hx
        rw [nested_polynomial_support, Finset.mem_sigma]
        exact ⟨Polynomial.mem_support_iff.2 fun h => eva_108 (by rw [h]; simp),
            MvPolynomial.mem_support_iff.2 eva_108⟩
      rw [h0, map_zero]
  · rintro ⟨h1, h2⟩ (_ | ⟨⟨i, m⟩, _⟩)
    · rw [hΦ, h1]
    · change MvPolynomial.aeval y (((local_derivation_defect W).coeff i).coeff m) = 0
      rw [h_loc_16179, h2, sub_self]
      simp

end System

section CommonModulusApproximation_1
variable {σ : Type} {U : Type*}

theorem complexity_option_specialization_le (u : U) (P : MvPolynomial (Option σ) ℤ) :
    coefficient_complexity (coefficient_complexity Int.natAbs) (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      ∑ d ∈ P.support, (P.coeff d).natAbs := by
  have h1 := nat_abs_submultiplicative.aeval_preserves_congruence (σ := U)
  refine (h1.aeval_preserves_congruence (σ := σ)).aeval_mem_complexity_filtration _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (coefficient_complexity_const_le h1.zero _).trans (coefficient_complexity_variable_le_one rfl (by simp) u)
    | some s => exact coefficient_complexity_variable_le_one h1.zero h1.one_le s
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact (coefficient_complexity_const_le h1.zero _).trans (coefficient_complexity_const_le rfl c)

theorem degree_option_specialization_le (u : U) (P : MvPolynomial (Option σ) ℤ) :
    coefficient_degree_bound MvPolynomial.totalDegree (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      P.totalDegree := by
  have d1 := total_degree_is_subadditive (R := ℤ) (σ := U)
  refine (d1.aeval_preserves_congruence (σ := σ)).aeval_mem_complexity_filtration _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (constant_value_le d1.zero _).trans ((MvPolynomial.totalDegree_X u).le)
    | some s => exact (mv_polynomial_var_weight_nonpos d1.zero d1.one s).trans (Nat.zero_le _)
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact Nat.le_zero.1 ((constant_value_le d1.zero _).trans (MvPolynomial.totalDegree_C c).le)

theorem place_bound_option_specialization {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    height_polynomial_bound g W) :
    place_polynomial_value (coefficient_complexity (coefficient_complexity Int.natAbs)) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤
      (W.natDegree + 1) * 2 ^ g := by
  have h2 := (nat_abs_submultiplicative.aeval_preserves_congruence (σ := U)).aeval_preserves_congruence (σ := σ)
  rw [place_polynomial_value_eq_sum h2.zero ((Polynomial.support_map_subset _ _).trans
    Polynomial.supp_subset_range_natDegree_succ)]
  calc _ ≤ ∑ i ∈ Finset.range (W.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => by
        rw [Polynomial.coeff_map]; exact (complexity_option_specialization_le u _).trans (hW.2 i).2
    _ = (W.natDegree + 1) * 2 ^ g := by simp

theorem coefficient_degree_option_specialization_le {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    height_polynomial_bound g W) :
    polynomial_coefficient_function_bound (coefficient_degree_bound MvPolynomial.totalDegree) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤ g := by
  have d2 := (total_degree_is_subadditive (R := ℤ) (σ := U)).aeval_preserves_congruence (σ := σ)
  refine (coefficient_bound_le_iff d2.zero).2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact (degree_option_specialization_le u _).trans (hW.2 i).1

variable [Fintype σ] [DecidableEq σ] {D : ℕ}

theorem coordinate_coefficient_complexity_bound (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    place_polynomial_value (coefficient_complexity (coefficient_complexity Int.natAbs)) (tangent_finrank_eq_trdeg_of_adjoin_eq_top (D := D) d fun j e => (MvPolynomial.X (c j e) :
        MvPolynomial U ℤ)) ≤
      1 + d * (D + 1) ^ Fintype.card σ := by
  have h1 := nat_abs_submultiplicative.aeval_preserves_congruence (σ := U)
  have h2 := h1.aeval_preserves_congruence (σ := σ)
  have h3 := h2.map_pow_and_aeval_of_map_mul_right
  have h_le_8709 : ∀ n, place_polynomial_value (coefficient_complexity (coefficient_complexity Int.natAbs))
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 1 := fun n =>
    (h3.pow_le_span_bounded_monomials _ n).trans (pow_le_one₀ (Nat.zero_le _) (place_polynomial_value_var_le h2.zero h2.one_le))
  have h_loc_16179 : ∀ j, coefficient_complexity (coefficient_complexity Int.natAbs) (∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ (D + 1) ^
          Fintype.card σ := by
    intro j
    refine (h2.bound_of_disjoint_prime_supports _ _).trans ?_
    calc _ ≤ ∑ _e : σ → Fin (D + 1), 1 := Finset.sum_le_sum fun e _ =>
          (coefficient_complexity_monomial_le h1.zero _ _).trans (coefficient_complexity_variable_le_one rfl (by simp) _)
      _ = (D + 1) ^ Fintype.card σ := by simp
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top]
  refine (h3.add_le _ _).trans (Nat.add_le_add (h_le_8709 d) ((h3.bound_of_disjoint_prime_supports _ _).trans ?_))
  calc _ ≤ ∑ _j : Fin d, (D + 1) ^ Fintype.card σ := Finset.sum_le_sum fun j _ =>
        (h3.mul_le _ _).trans ((Nat.mul_le_mul ((place_polynomial_value_const_le h2.zero _).trans (h_loc_16179 j)) (h_le_8709
            _)).trans
          (by rw [mul_one]))
    _ = d * (D + 1) ^ Fintype.card σ := by simp

theorem coordinate_total_degree_bound (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    polynomial_coefficient_function_bound (coefficient_degree_bound MvPolynomial.totalDegree)
      (tangent_finrank_eq_trdeg_of_adjoin_eq_top (D := D) d fun j e => (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ 1 := by
  have d1 := total_degree_is_subadditive (R := ℤ) (σ := U)
  have d2 := d1.aeval_preserves_congruence (σ := σ)
  have d3 := d2.map_pow_and_aeval_of_map_mul_right
  have h_le_8709 : ∀ n, polynomial_coefficient_function_bound (coefficient_degree_bound MvPolynomial.totalDegree)
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 0 := fun n =>
    (d3.pow_le_span_bounded_monomials _ n).trans (by rw [Nat.le_zero.1 (polynomial_var_weight_nonpos d2.zero d2.one), mul_zero])
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top]
  refine (d3.add_le _ _).trans (max_le ((h_le_8709 d).trans (Nat.zero_le _)) (d3.bound_of_disjoint_prime_supports _ _ fun j _ =>
      ?_))
  refine (d3.mul_le _ _).trans ?_
  rw [Nat.le_zero.1 (h_le_8709 _), Nat.add_zero]
  exact (polynomial_const_weight_le d2.zero _).trans (d2.bound_of_disjoint_prime_supports _ _ fun e _ =>
    (monomial_bound_le_coeff d1.zero _ _).trans (MvPolynomial.totalDegree_X _).le)

end CommonModulusApproximation_1

section h_arg_446
variable {σ : Type} [Fintype σ] [DecidableEq σ] {D a b : ℕ}

theorem derivation_defect_complexity_bound {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : height_polynomial_bound g W) :
    place_polynomial_value (coefficient_complexity (coefficient_complexity Int.natAbs)) (local_derivation_defect (D := D) (a := a) (b := b) W) ≤ (W.natDegree +
        1) * 2 ^ g +
      (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h3 := ((nat_abs_submultiplicative.aeval_preserves_congruence (σ := polynomial_coordinate_space_1 σ D a b)).aeval_preserves_congruence (σ := σ)).map_pow_and_aeval_of_map_mul_right
  rw [local_derivation_defect]
  exact (h3.functional_sub_le_of_replacement _ _).trans (Nat.add_le_add (place_bound_option_specialization _ W hW)
    ((h3.mul_le _ _).trans (Nat.mul_le_mul (coordinate_coefficient_complexity_bound _ _) (coordinate_coefficient_complexity_bound _ _))))

theorem degree_local_derivation_defect_le {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : height_polynomial_bound g W) :
    polynomial_coefficient_function_bound (coefficient_degree_bound MvPolynomial.totalDegree) (local_derivation_defect (D := D) (a := a) (b := b) W) ≤ g + 2 := by
  have d3 := ((total_degree_is_subadditive (R := ℤ) (σ := polynomial_coordinate_space_1 σ D a b)).aeval_preserves_congruence (σ := σ)).map_pow_and_aeval_of_map_mul_right
  rw [local_derivation_defect]
  refine (d3.functional_sub_le_of_replacement _ _).trans (max_le ((coefficient_degree_option_specialization_le _ W hW).trans (Nat.le_add_right _ _)) ?_)
  exact (d3.mul_le _ _).trans ((Nat.add_le_add (coordinate_total_degree_bound _ _) (coordinate_total_degree_bound _ _)).trans (by
      omega))

theorem polynomial_substitution_identity (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    (nested_polynomial_support (D := D) (a := a) (b := b) W).card ≤
      place_polynomial_value (coefficient_complexity (coefficient_complexity Int.natAbs)) (local_derivation_defect (D := D) (a := a) (b := b) W) := by
  have hpos : ∀ x : MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ,
      x ≠ 0 → 1 ≤ coefficient_complexity Int.natAbs x := fun x hx =>
    (Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hx)).trans_le
      (support_card_le_coefficient_complexity (fun c hc => Int.natAbs_pos.2 hc) x)
  rw [nested_polynomial_support, Finset.card_sigma, place_polynomial_value]
  exact Finset.sum_le_sum fun i _ => support_card_le_coefficient_complexity hpos _

theorem equation_complexity_bound {g : ℕ} (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    height_polynomial_bound g W)
    (h_cont_57 : Φ.natDegree ≤ g) (h_cont_19 : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) (x) :
    (eqns (D := D) (a := a) (b := b) Φ W x).totalDegree ≤ g + 2 ∧
      coefficient_complexity Int.natAbs (eqns (D := D) (a := a) (b := b) Φ W x) ≤ (g + 1) * 2 ^ g +
        (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h1 := nat_abs_submultiplicative.aeval_preserves_congruence (σ := polynomial_coordinate_space_1 σ D a b)
  have d1 := total_degree_is_subadditive (R := ℤ) (σ := polynomial_coordinate_space_1 σ D a b)
  have e : ∀ c : ℤ,
      algebraMap ℤ (MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ) c = MvPolynomial.C c := fun c => by
    rw [eq_intCast]; simp
  have hc : ∀ c : ℤ,
      coefficient_complexity Int.natAbs (algebraMap ℤ (MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ) c) ≤ c.natAbs := fun c =>
      by
    rw [e]; exact coefficient_complexity_const_le rfl c
  rcases x with _ | ⟨⟨i, m⟩, _⟩
  · refine ⟨(d1.aeval_le_sum_abs_coeff _ (MvPolynomial.totalDegree_X _).le (fun c => by
      rw [eq_intCast, show ((c : MvPolynomial (polynomial_coordinate_space_1 σ D a b) ℤ)) = MvPolynomial.C c by simp,
        MvPolynomial.totalDegree_C]) Φ).trans (by omega), ?_⟩
    refine (h1.aeval_le_sum_abs_coeff _ (coefficient_complexity_variable_le_one rfl (by simp) _) hc Φ).trans (le_trans ?_
        (Nat.le_add_right _ _))
    calc _ ≤ ∑ _i ∈ Finset.range (Φ.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => h_cont_19 i
      _ = (Φ.natDegree + 1) * 2 ^ g := by simp
      _ ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  · have d2 := d1.aeval_preserves_congruence (σ := σ)
    have hn := hW.1
    refine ⟨le_trans ((coeff_bound_le_iff d1.zero).1 ((coefficient_bound_le_iff d2.zero).1 (degree_local_derivation_defect_le W hW) i)
        m) le_rfl, ?_⟩
    refine (coeff_le_coefficient_complexity h1.zero _ m).trans ((coeff_le_place_polynomial_value h1.aeval_preserves_congruence.zero _ i).trans ((derivation_defect_complexity_bound W
        hW).trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end h_arg_446

end PolynomialHom
end w_arith.number_field_absolute_value_condition_33
