import P.SmoothDiscriminantChart_M72512
import P.ExistsUniversalSupportPolynomial_M19414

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
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((witt_coordinate_matrix_lift_1 p ρ x v A q).coeff j)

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
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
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
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialise_1, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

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

end

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialRelations_6
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

private def graded_piece_1 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section h_arg_6785
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem submodule_filtration_multiplicative (p m : ℕ) (μ : Type) :
    MultiplicativeAlgebraFiltration (ring_filtration_of_submodules (μ := μ) p m (graded_piece_1 K S)) := by
  apply multiplicative_filtration_of_submodules
  · intro U a b hab
    unfold graded_piece_1
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [graded_piece_1]
  · intro a b U U'
    unfold graded_piece_1
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem polynomial_mem_submodule_filtration {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : Pol_101 S fun _ : μ => m + 1) : f ∈ ring_filtration_of_submodules p m (graded_piece_1 K S) n := by
  refine fun d => ?_
  unfold graded_piece_1
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem nonneg_weight_of_coeff_ne_zero {p m : ℕ} {μ : Type} {n : ℤ} {f : Pol_101 S fun _ : μ => m + 1}
    (hf : f ∈ ring_filtration_of_submodules p m (graded_piece_1 K S) n) {d : Mat_100 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : RelationTerm fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold graded_piece_1 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem generator_mem_submodule_filtration {p m : ℕ} {μ : Type} (w : RelationTerm fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : Pol_101 S fun _ : μ => m + 1) ∈ ring_filtration_of_submodules p m (graded_piece_1 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold graded_piece_1
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end h_arg_6785

private theorem relation_term_weight_bound_1 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : RelationTerm fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a : ℕ) : ℤ) := by
  simp only [index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem sum_relation_term_weight_bound {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : RelationTerm fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem witt_substitution_bound [DecidableEq σ] [DecidableEq ν] (hSub : CharacteristicPhaseAction) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : Mat_100 fun _ : σ ⊕ ν => m + 1)
    (I : Mat_100 fun _ : κ => m + 1) (d : Mat_100 fun _ : ν × A => m + 1)
    (h : ((ev (Pol_101 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (lift_witt_coordinates_1 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, exists_ring_maps_with_nilpotent_images p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a +
      Finsupp.weight (fun q : RelationTerm fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (Pol_101 S fun _ : ν × A => m + 1) := ring_filtration_of_submodules p m (graded_piece_1 K S)
  have hΦ : MultiplicativeAlgebraFiltration Φ := submodule_filtration_multiplicative p m (ν × A)
  let ω : (RelationTerm fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (Pol_101 S fun _ : ν × A => m + 1),
      GradedFractionGenerators p m Φ ω 0 (WittVector.map (C : _ →+* finite_polynomial_family m S ν κ A) s) := fun s =>
    GradedFractionGenerators.witt_constant_map_identity s fun j _ => polynomial_mem_submodule_filtration (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, GradedFractionGenerators p m Φ ω 0
      (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (Pol_101 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, GradedFractionGenerators p m Φ ω 0
      (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (Pol_101 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have h_mem_848 : ∀ a ∈ A, GradedFractionGenerators p m Φ ω Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1)
      (Pol_101 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine GradedFractionGenerators.exists_universal_support_polynomial hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have h_loc_15520 : ∀ a ∉ A, GradedFractionGenerators p m Φ ω (Γ + 1)
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine GradedFractionGenerators.exists_universal_support_polynomial hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have h_loc_14801 : ∀ a, GradedFractionGenerators p m Φ ω Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) (Pol_101 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact h_mem_848 a ha
    · exact GradedFractionGenerators.mono hΦ (by omega) (h_loc_15520 a ha)
  have h_loc_19247 : ∀ l, GradedFractionGenerators p m Φ ω Γ (witt_row_polynomial v A l) := by
    intro l
    refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => ?_
    exact GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ (hS (v l a)) (h_loc_14801 a))
  have hx : ∀ l, GradedFractionGenerators p m Φ ω 0 (WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) :=
      fun l => hS _
  have h_loc_17045 : ∀ q, GradedFractionGenerators p m Φ ω 1 (WittVector.map (C : _ →+* finite_polynomial_family m S ν κ A)
      (witt_subset_coordinate (m := m) ρ x v A q)) := by
    intro q
    refine GradedFractionGenerators.witt_constant_map_identity _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [witt_subset_coordinate, WittVector.coeff_mk, dif_pos hj']
    refine generator_mem_submodule_filtration _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have h_loc_11712 : ∀ l, GradedFractionGenerators p m Φ ω (γ l) (lift_witt_coordinates_1 ρ x v A l) := by
    rintro (s | i)
    · exact h_loc_19247 (.inl s)
    · have hT := (GradedFractionGenerators.exists_eval_sub_eq_sum hSub hΦ (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) (witt_row_polynomial v A) hK hx
        (Int.natCast_nonneg Γ) h_loc_19247 (ρ i)).2
      show GradedFractionGenerators p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.add hSub hΦ (GradedFractionGenerators.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a ha => ?_
        have h0 : GradedFractionGenerators p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (finite_polynomial_family m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (finite_polynomial_family m S ν κ A)) (v l a)) :=
          GradedFractionGenerators.pol_100 hSub hΦ _ _ fun l _ =>
            GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ (GradedFractionGenerators.eval hSub hΦ _ _ hK hx _) (hS _))
        exact GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ h0 (h_loc_15520 a (Finset.mem_compl.1 ha)))
      · refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun a _ => ?_
        exact GradedFractionGenerators.mono hΦ (by omega) (GradedFractionGenerators.mul hSub hΦ (h_loc_17045 (i, a)) (h_mem_848 a a.2))
  have hM := GradedFractionGenerators.graded_witt_substitution_bound hSub hΦ γ (lift_witt_coordinates_1 ρ x v A) h_loc_11712 I' I
  have h0 := nonneg_weight_of_coeff_ne_zero hM h
  rw [relation_term_weight_bound_1 hΓ A I, sum_relation_term_weight_bound hΓ I'] at h0
  omega

end w_arith.FixedDegree_1.PolynomialRelations_6

end
