import P.WittLiftOfMatrix_M47094

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialRelations_6
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev finite_polynomial_family (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  Pol_101 (Pol_101 S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def witt_subset_coordinate (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (Pol_101 S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C ((witt_coordinate_matrix_lift_1 p ρ x v A q).coeff j)

def specialise_1 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (Pol_101 S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (witt_coordinate_matrix_lift_1 p ρ x v A q.1.1).coeff q.1.2

def witt_row_polynomial (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (finite_polynomial_family m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * exists_universal_support_polynomial p (fun _ : κ => m + 1) _ a

def lift_witt_coordinates_1 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    WittCoordinateLift p (σ ⊕ ν) (finite_polynomial_family m S ν κ A) :=
  Sum.elim (fun s => witt_row_polynomial v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        witt_row_polynomial v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * witt_row_polynomial v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * exists_universal_support_polynomial p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (witt_subset_coordinate (m := m) ρ x v A (i, a)) *
      exists_universal_support_polynomial p (fun _ : κ => m + 1) _ a


private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem specialise_comp_algebra_map :
    (C : S →+* Pol_101 S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (Pol_101 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem specialise_witt_matrix (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (specialise_1 (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise_1, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

private theorem specialise_polynomial_matrix (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (finite_polynomial_family m S ν κ A)) = algebraMap K (Pol_101 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    specialise_witt_matrix, MvPolynomial.algebraMap_apply]

private theorem witt_map_algebra_map (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, specialise_witt_matrix, WittVector.map_coeff]

private theorem map_universal_witt_polynomial_1 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom)
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) =
        exists_universal_support_polynomial p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem witt_map_specialise_entry (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (Pol_101 S fun _ : ν × A => m + 1) →+* finite_polynomial_family m S ν κ A)
        (witt_subset_coordinate (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) (witt_coordinate_matrix_lift_1 p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, witt_subset_coordinate, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise_1]
    exact aeval_X _ _
  · rw [specialise_witt_matrix]

private theorem witt_map_specialise_variable (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom)
      (witt_row_polynomial (m := m) v A l) = witt_lift_of_matrix p m v l := by
  simp only [witt_row_polynomial, witt_lift_of_matrix, map_sum, map_mul, witt_map_algebra_map, map_universal_witt_polynomial_1]

private theorem witt_lift_algebra_map (x : WittCoordinateLift p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) (witt_vector_mv_polynomial_eval p K x P) =
      eval₂ (WittVector.map (algebraMap K (Pol_101 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [w_arith.exists_symplectic_action_with_shift.cartier_image_condition.witt_vector_mv_polynomial_eval, coe_eval₂Hom, map_eval₂, specialise_comp_algebra_map]

private theorem deform_witt_lift_inl (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    deform_witt_lift p m ρ x v (.inl s) = witt_lift_of_matrix p m v (.inl s) := by
  simp [deform_witt_lift, witt_substitution_family]

private theorem eval_deformed_witt_lift (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    deform_witt_lift p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (Pol_101 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + witt_lift_of_matrix p m v l) (ρ i) -
      WittVector.map C (witt_vector_mv_polynomial_eval p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1)) (witt_lift_of_matrix p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (Pol_101 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + witt_lift_of_matrix p m v l)) ?_ ?_)
  · simp only [deform_witt_lift, witt_substitution_family, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem relation_weight_bound_1 {ι : Type} (d : Mat_100 fun _ : ι => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : RelationTerm fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem witt_map_specialise_lift (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom)
      (lift_witt_coordinates_1 ρ x v A l) = deform_witt_lift p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [lift_witt_coordinates_1, Sum.elim_inl]
    rw [witt_map_specialise_variable, deform_witt_lift_inl]
  | inr i =>
    rw [eval_deformed_witt_lift]
    simp only [lift_witt_coordinates_1, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      specialise_polynomial_matrix, witt_map_algebra_map, witt_map_specialise_variable, map_universal_witt_polynomial_1, witt_map_specialise_entry,
      ← witt_lift_algebra_map, witt_coordinate_matrix_lift_1]
    have hsum : ∑ l, WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1)
          (witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))) * witt_lift_of_matrix p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1)
          (witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            exists_universal_support_polynomial p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1)
          (witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            exists_universal_support_polynomial p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1)
          (witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            exists_universal_support_polynomial p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [witt_lift_of_matrix, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem witt_coordinate_evaluation_formula (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : Mat_100 fun _ : σ ⊕ ν => m + 1) (I : Mat_100 fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (deform_witt_lift p m ρ x v) (monomial I' 1)).coeff I =
      specialise_1 ρ x v A ((ev (Pol_101 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (lift_witt_coordinates_1 ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (witt_map_specialise_lift (m := m) ρ x v A)
  rw [← hN]
  have exi_115 : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom)
        (lift_witt_coordinates_1 (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (specialise_1 (m := m) ρ x v A).toRingHom
        (ev (Pol_101 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (lift_witt_coordinates_1 ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [exi_115, coeff_map]
  rfl

theorem atlas_coefficient_bound (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittCoordinateLift p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : Pol_101 S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    specialise_1 ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), witt_coefficient_span p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, blo_104⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have h_monic_17 : specialise_1 ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (witt_coordinate_matrix_lift_1 p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [specialise_1, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [h_monic_17]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) blo_104
  have exists_weighted_homogeneous_monic_relation := relation_weight_bound_1 (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, exists_weighted_homogeneous_monic_relation]
  · rw [weight_filtration_1, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, exists_weighted_homogeneous_monic_relation]
end Frame

end w_arith.FixedDegree_1.PolynomialRelations_6
