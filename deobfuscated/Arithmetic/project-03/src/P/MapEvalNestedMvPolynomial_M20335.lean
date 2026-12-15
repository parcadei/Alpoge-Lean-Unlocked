module
public import P.PolynomialSizeBounds_M02302
public import P.ContDiffClmApplyOfContDiff_M74472
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.PolynomialSubstitution_9
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.local_taylor_congruence w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section projective_valuation_matrix_condition
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_eval_nested (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (eval_nested_mv_polynomial c x) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [eval_nested_mv_polynomial]
  · intro i; cases i <;> simp [eval_nested_mv_polynomial]

theorem map_eval_nested_mv_polynomial (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_eval_nested]; rfl

theorem derivation_eval_nested_polynomial (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [eval_polynomial_mv_polynomial, Polynomial.hom_eval₂, comp_eval_nested]

theorem solution_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : graded_configuration_bound I c) : graded_configuration_bound I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem presentation_map {Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : DifferentialGenericPoint 𝓜 c T Θ v) :
    DifferentialGenericPoint 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_eval_nested_mv_polynomial]; exact h1.map φ, by rw [← derivation_eval_nested_polynomial, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_eval_nested_mv_polynomial, ← derivation_eval_nested_polynomial, ← map_mul, h3 f]

end projective_valuation_matrix_condition

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem verschiebung_iterate_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem frobenius_iterate_coeff_zero [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem analytic_factor_vanishes [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_iterate_mul]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem witt_simple_root_unique [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (analytic_factor_vanishes hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem is_unit_of_is_unit_constant_coeff [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem witt_congruent_of_truncate_eq {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : MonicPlaneModel n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem truncate_eq_of_congruent {n : ℕ} {a b : WittVector p R} (h : MonicPlaneModel n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def polynomial_list (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def indexed_polynomial_component (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomial_list q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (polynomial_list q).get i * Polynomial.C (Ring.inverse ((polynomial_list q).get i).leadingCoeff)

def polynomial_list_entry (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (polynomial_list q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, indexed_polynomial_component q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem polynomial_list_get_dvd (i : Fin (polynomial_list q).length) : (polynomial_list q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem polynomial_list_get_irreducible (i : Fin (polynomial_list q).length) :
    Irreducible ((polynomial_list q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem is_unit_leading_coeff_get (hq : q.Monic) (i : Fin (polynomial_list q).length) :
    IsUnit ((polynomial_list q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := polynomial_list_get_dvd i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem is_unit_inverse_leading_constant (hq : q.Monic) (i : Fin (polynomial_list q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((polynomial_list q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (is_unit_leading_coeff_get hq i).unit ▸
    (is_unit_leading_coeff_get hq i).unit⁻¹.isUnit)

theorem indexed_component_monic (hq : q.Monic) (i : Fin (polynomial_list q).length) :
    (indexed_polynomial_component q i).Monic := by
  have hu := is_unit_leading_coeff_get hq i
  unfold indexed_polynomial_component Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem indexed_component_irreducible (hq : q.Monic) (i : Fin (polynomial_list q).length) :
    Irreducible (indexed_polynomial_component q i) :=
  (associated_mul_unit_right ((polynomial_list q).get i) _ (is_unit_inverse_leading_constant hq i)).irreducible_iff.mp
    (polynomial_list_get_irreducible i)

theorem prod_indexed_components (hq : q.Monic) : ∏ i, indexed_polynomial_component q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => indexed_component_monic hq i) hq ?_
  have h1 : Associated (∏ i, indexed_polynomial_component q i) (∏ i, (polynomial_list q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (is_unit_inverse_leading_constant hq i)
  have h2 : ∏ i, (polynomial_list q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, polynomial_list, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem indexed_factor_mul_complement (hq : q.Monic) (i : Fin (polynomial_list q).length) :
    indexed_polynomial_component q i * polynomial_list_entry q i = q := by
  rw [polynomial_list_entry, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_indexed_components hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem total_degree_aeval_le_of_weighted_homogeneous {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem total_degree_nested_eval_le {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (eval_nested_mv_polynomial (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : eval_nested_mv_polynomial (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [eval_nested_mv_polynomial, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact total_degree_aeval_le_of_weighted_homogeneous _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem total_degree_option_equiv_symm_le_1 {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aeval_option_equiv_symm {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducible_map_of_retraction {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hlo_120 : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have eva_108 : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ eva_108
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hlo_120] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hlo_120]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section NormalizedMomentBounds
variable (k : Type) [Field k] (s n : ℕ)

abbrev polynomial_coefficient_ring : Type := Pol_101 k fun _ : Fin s => n

abbrev factorization_ring : Type := FractionRing (polynomial_coefficient_ring k s n)

def coordinate_relation_term_3 (hn : 0 < n) (l : Fin s) : RelationTerm fun _ : Fin s => n := ⟨(l, 0), hn⟩

def constant_degree_atlas (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] polynomial_coefficient_ring k s n :=
  rename (coordinate_relation_term_3 s n hn)

def coefficient_specialization : polynomial_coefficient_ring k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : RelationTerm (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem degree_map_comp_eq_id (hn : 0 < n) :
    (coefficient_specialization k s n).toRingHom.comp (constant_degree_atlas k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (coefficient_specialization k s n).comp (constant_degree_atlas k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, constant_degree_atlas, rename_X, coefficient_specialization, aeval_X]
      simp [coordinate_relation_term_3]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem constant_degree_atlas_injective (hn : 0 < n) : Function.Injective (constant_degree_atlas k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [coordinate_relation_term_3] using congrArg (fun v : RelationTerm (fun _ : Fin s => n) => v.1.1) h

def factorization_ring_hom (hn : 0 < n) : MvPolynomial (Fin s) k →+* factorization_ring k s n :=
  (algebraMap (polynomial_coefficient_ring k s n) (factorization_ring k s n)).comp (constant_degree_atlas k s n hn).toRingHom

def indexed_polynomial_lift_1 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (polynomial_list q).length) : Polynomial (factorization_ring k s n) :=
  (indexed_polynomial_component q i).map (factorization_ring_hom k s n hn)

theorem indexed_lift_irreducible {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (polynomial_list q).length) : Irreducible (indexed_polynomial_lift_1 k s n q hn i) := by
  rw [indexed_polynomial_lift_1, factorization_ring_hom, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((indexed_component_monic hq i).map _)).mp
    (irreducible_map_of_retraction _ _ (degree_map_comp_eq_id k s n hn) (indexed_component_monic hq i)
      (indexed_component_irreducible hq i))

end NormalizedMomentBounds

section scalar_tower_polynomial_relation_condition
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ Unit)
  (c : γ → WittVector p (padic_matrix_set_transform p))

def eval_right_variables : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (padic_matrix_set_transform p) :=
  eval_nested_mv_polynomial (fun g => C ((c g).coeff 0)) X

def padic_coordinate_polynomial : MvPolynomial (Fin s) (padic_matrix_set_transform p) := eval_right_variables (s := s) c 𝓜.dl

def padic_auxiliary_polynomial_1 : Polynomial (MvPolynomial (Fin s) (padic_matrix_set_transform p)) := 𝓜.W.map (eval_right_variables c)

theorem padic_auxiliary_polynomial_monic : (padic_auxiliary_polynomial_1 𝓜 c).Monic := 𝓜.monic.1.map _

theorem constant_coeff_eq_algebra_map {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    (ψ : MvPolynomial (Fin s) (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] S) :
    (ψ : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (padic_matrix_set_transform p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem eval_constant_witt_coordinates {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    (ψ : MvPolynomial (Fin s) (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_nested_mv_polynomial (fun g => algebraMap (padic_matrix_set_transform p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (eval_right_variables c f) := by
  have h := map_eval_nested_mv_polynomial (ψ : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [constant_coeff_eq_algebra_map] at h
  rw [eval_right_variables]
  exact h.symm

theorem eval_nested_coeff_zero {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    (ψ : MvPolynomial (Fin s) (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial (fun g => algebraMap (padic_matrix_set_transform p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (eval_right_variables c)).map (ψ : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, eval_polynomial_mv_polynomial, eval_right_variables, comp_eval_nested, constant_coeff_eq_algebra_map]
  rfl

abbrev witt_vector_family (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)

theorem constant_coeff_comp_witt_map (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] :
    WittVector.constantCoeff ∘ witt_vector_family c S = fun g => algebraMap (padic_matrix_set_transform p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def matrix_period_point {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S) :
    MvPolynomial (Fin s) (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] S :=
  aeval fun l => (T l).coeff 0

theorem coeff_zero_nested_eval {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval_nested_mv_polynomial (witt_vector_family c S) T f).coeff 0 = matrix_period_point T (eval_right_variables c f) := by
  have h := map_eval_nested_mv_polynomial WittVector.constantCoeff (witt_vector_family c S) T f
  rw [constant_coeff_comp_witt_map] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => matrix_period_point T (X l) := by
    funext l; simp [matrix_period_point]
  rw [← WittVector.constantCoeff_apply, h, hx, eval_constant_witt_coordinates]

theorem constant_coeff_specialized_polynomial {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    (T : WittCoordinateLift p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (eval_polynomial_mv_polynomial (witt_vector_family c S) T θ a).coeff 0 =
      ((a.map (eval_right_variables c)).map (matrix_period_point T : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* S)).eval
        (θ.coeff 0) := by
  have h := derivation_eval_nested_polynomial WittVector.constantCoeff (witt_vector_family c S) T θ a
  rw [constant_coeff_comp_witt_map] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => matrix_period_point T (X l) := by
    funext l; simp [matrix_period_point]
  rw [← WittVector.constantCoeff_apply, h, hx, eval_nested_coeff_zero, WittVector.constantCoeff_apply]

variable {c}

theorem auxiliary_polynomial_specialization_bound {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) {F : Type} [Field F] [Algebra (padic_matrix_set_transform p) F] (T : WittCoordinateLift p (Fin s) F) (r : F)
    (hd : matrix_period_point T (padic_coordinate_polynomial 𝓜 c) ≠ 0)
    (hr : ((padic_auxiliary_polynomial_1 𝓜 c).map (matrix_period_point T : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : WittCoordinateLift p Φ F), Θ.coeff 0 = r ∧ WittCoordinatePoint 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (padic_matrix_set_transform p) F).injective p
  have h_exists_135 : graded_configuration_bound I (fun g => algebraMap (padic_matrix_set_transform p) F ((c g).coeff 0)) :=
    solution_map ((algebraMap (padic_matrix_set_transform p) F).comp WittVector.constantCoeff) hc
  have h_loc_12342 : IsUnit (eval_nested_mv_polynomial (fun g => algebraMap (padic_matrix_set_transform p) F ((c g).coeff 0))
      (fun l => matrix_period_point T (X l)) 𝓜.dl) := by
    rw [eval_constant_witt_coordinates]; exact hd.isUnit
  have h_ne_zero_699 : eval_polynomial_mv_polynomial (fun g => algebraMap (padic_matrix_set_transform p) F ((c g).coeff 0)) (fun l => matrix_period_point T (X l)) r
      𝓜.W = 0 := by
    rw [eval_nested_coeff_zero]; exact hr
  have has_deriv_at_radial_eval := (hM F _ _ r (fun f => ↑h_loc_12342.unit⁻¹ * eval_polynomial_mv_polynomial (fun g => algebraMap (padic_matrix_set_transform p) F
    ((c g).coeff 0)) (fun l => matrix_period_point T (X l)) r (𝓜.el f)) h_exists_135 h_loc_12342 h_ne_zero_699
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [eval_nested_coeff_zero] at has_deriv_at_radial_eval
  obtain ⟨Θ, hΘ, h_le_3767⟩ := intermediate_field_integrality_condition.local_taylor_congruence_1 p F 1 (𝓜.W.map (eval_nested_mv_polynomial (witt_vector_family c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (eval_polynomial_mv_polynomial (witt_vector_family c F) T _ 𝓜.W).coeff 0 = 0
      rw [constant_coeff_specialized_polynomial, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((eval_polynomial_mv_polynomial (witt_vector_family c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [constant_coeff_specialized_polynomial, WittVector.teichmuller_coeff_zero]
      exact has_deriv_at_radial_eval)
  have hdl : IsUnit (eval_nested_mv_polynomial (witt_vector_family c F) T 𝓜.dl) :=
    is_unit_of_is_unit_constant_coeff (by rw [coeff_zero_nested_eval]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * eval_polynomial_mv_polynomial (witt_vector_family c F) T Θ (𝓜.el f),
    (h_le_3767 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def witt_lift_transform {F : Type} [CommRing F] (n : ℕ) (T : WittCoordinateLift p (Fin s) F) : WittCoordinateLift p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem exists_derivative_of_vanishing {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (padic_matrix_set_transform p) F]
    {T : WittCoordinateLift p (Fin s) F} {Θ : WittVector p F} {v : WittCoordinateLift p Φ F} (h : WittCoordinatePoint 𝓜 p c T Θ v) :
    ∃ (scale_eq_1 : WittVector p F) (v' : WittCoordinateLift p Φ F), WittCoordinatePoint 𝓜 p c (witt_lift_transform n T) scale_eq_1 v' ∧
      scale_eq_1.coeff 0 = Θ.coeff 0 ∧ ∀ f, MonicPlaneModel n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (padic_matrix_set_transform p) F).injective p
  obtain ⟨hdl, hW, h_le_2620⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ witt_lift_transform n T = tr ∘ T := funext fun l =>
    truncate_eq_of_congruent fun j hj => by simp [witt_lift_transform, hj]
  have h_exists_135 : graded_configuration_bound I (witt_vector_family c F) :=
    solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) F)) hc
  have scaled_root_bound : ∀ θ a, tr (eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) θ a) =
      tr (eval_polynomial_mv_polynomial (witt_vector_family c F) T θ a) := fun θ a => by
    rw [derivation_eval_nested_polynomial, derivation_eval_nested_polynomial, hT]
  have hat : ∀ f, tr (eval_nested_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) f) =
      tr (eval_nested_mv_polynomial (witt_vector_family c F) T f) := fun f => by
    rw [map_eval_nested_mv_polynomial, map_eval_nested_mv_polynomial, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    witt_congruent_of_truncate_eq h 0 hn
  have has_deriv_at_radial_eval := (hM _ (witt_vector_family c F) T Θ v h_exists_135 hdl hW h_le_2620).1
  obtain ⟨scale_eq_1, h_ne_zero_973, h_loc_17312⟩ := intermediate_field_integrality_condition.local_taylor_congruence_1 p F n
    (𝓜.W.map (eval_nested_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply witt_congruent_of_truncate_eq
      change tr (eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) Θ 𝓜.W) = tr 0
      rw [scaled_root_bound, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) Θ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [h0 (scaled_root_bound Θ _)]
      exact has_deriv_at_radial_eval.map WittVector.constantCoeff)
  have h_loc_17790 : IsUnit (eval_nested_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) 𝓜.dl) :=
    is_unit_of_is_unit_constant_coeff (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have h_loc_4356 : tr scale_eq_1 = tr Θ := truncate_eq_of_congruent h_loc_17312
  refine ⟨scale_eq_1, fun f => ↑h_loc_17790.unit⁻¹ * eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) scale_eq_1 (𝓜.el f),
    ⟨h_loc_17790, by rw [Polynomial.eval_map] at h_ne_zero_973; exact h_ne_zero_973,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, h_loc_17312 0 hn, fun f => ?_⟩
  apply witt_congruent_of_truncate_eq
  apply (hdl.map tr).mul_left_cancel
  have e1 : eval_nested_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) 𝓜.dl * (↑h_loc_17790.unit⁻¹ *
      eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) scale_eq_1 (𝓜.el f)) =
        eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) scale_eq_1 (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) scale_eq_1 (𝓜.el f)) =
      tr (eval_polynomial_mv_polynomial (witt_vector_family c F) T Θ (𝓜.el f)) := by
    rw [derivation_eval_nested_polynomial, derivation_eval_nested_polynomial, hT, h_loc_4356]
  calc tr (eval_nested_mv_polynomial (witt_vector_family c F) T 𝓜.dl) * tr (↑h_loc_17790.unit⁻¹ *
        eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) scale_eq_1 (𝓜.el f)) =
        tr (eval_nested_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) 𝓜.dl * (↑h_loc_17790.unit⁻¹ *
          eval_polynomial_mv_polynomial (witt_vector_family c F) (witt_lift_transform n T) scale_eq_1 (𝓜.el f))) := by rw [← hat, ← map_mul]
    _ = tr (eval_polynomial_mv_polynomial (witt_vector_family c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (eval_nested_mv_polynomial (witt_vector_family c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, h_le_2620 f]

end scalar_tower_polynomial_relation_condition

end w_arith.V.CoprimeSumHypotheses.PolynomialSubstitution_9
