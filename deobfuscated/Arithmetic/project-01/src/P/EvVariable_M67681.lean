import P.PolynomialSizeBounds_M30886

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace witt_complexity_transfer

variable {p : ℕ} {K : Type} [Field K]

theorem eval_frobenius_scaling [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittCoordinateLift.map, WittVector.map_coeff]

theorem ev_eq_of_truncate_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : WittCoordinateLift p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem truncate_witt_eval_congr [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : WittCoordinateLift p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (witt_vector_mv_polynomial_eval p K z P) = WittVector.truncate n (witt_vector_mv_polynomial_eval p K z' P) := by
  unfold witt_vector_mv_polynomial_eval
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem map_witt_polynomial_eval_1 [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : WittCoordinateLift p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (witt_vector_mv_polynomial_eval p K z P) = witt_vector_mv_polynomial_eval p K (WittCoordinateLift.map f.toRingHom z) P := by
  unfold witt_vector_mv_polynomial_eval
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ev_variable {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittCoordinateLift p ι S) (v : RelationTerm dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_eval_universal_witt [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittCoordinateLift p ι S) (l : ι) :
    WittVector.truncate n
        (WittCoordinateLift.map (ev K (fun _ : ι => n) z).toRingHom (exists_universal_support_polynomial p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, WittCoordinateLift.map, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, j.2,
    dite_true]
  exact ev_variable _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def analytic_coordinate_data : AnalyticCoordinateData K n α := (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0

abbrev evaluation_index_type : Type := Localization.Away (analytic_coordinate_data p K n den)

def mapped_polynomial_witt_lift : WittCoordinateLift p α (evaluation_index_type p K n den) :=
  WittCoordinateLift.map (IsScalarTower.toAlgHom K (AnalyticCoordinateData K n α) (evaluation_index_type p K n den)).toRingHom
    (exists_universal_support_polynomial p (fun _ : α => n) K)

theorem witt_denominator_constant_coeff :
    (witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) den).coeff 0 =
      algebraMap _ (evaluation_index_type p K n den) (analytic_coordinate_data p K n den) := by
  rw [mapped_polynomial_witt_lift, ← map_witt_polynomial_eval_1, WittVector.map_coeff]
  rfl

def distinguished_witt_unit [CharP (evaluation_index_type p K n den) p] : (WittVector p (evaluation_index_type p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (analytic_coordinate_data p K n den)).unit)
    (A := witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) den) (by
      rw [witt_denominator_constant_coeff, IsUnit.unit_spec])

def sum_variables_witt_coordinate_lift [CharP (evaluation_index_type p K n den) p] : WittCoordinateLift p (α ⊕ β) (evaluation_index_type p K n den) :=
  Sum.elim (mapped_polynomial_witt_lift p K n den) fun l =>
    ↑(distinguished_witt_unit p K n den)⁻¹ * witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) (num l)

theorem eval_witt_constant_coeff (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p α S) :
    ev K (fun _ : α => n) x (analytic_coordinate_data p K n den) = (witt_vector_mv_polynomial_eval p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (truncate_witt_eval_congr n _ x (truncate_eval_universal_witt (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← map_witt_polynomial_eval_1, WittVector.map_coeff]
  rfl

def localized_witt_eval (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p α S)
    (h : IsUnit ((witt_vector_mv_polynomial_eval p K x den).coeff 0)) : evaluation_index_type p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (analytic_coordinate_data p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, eval_witt_constant_coeff p K n den hn]
    exact h.pow k)

theorem localized_eval_algebra_map (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p α S)
    (h : IsUnit ((witt_vector_mv_polynomial_eval p K x den).coeff 0)) (r : AnalyticCoordinateData K n α) :
    localized_witt_eval p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [localized_witt_eval, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem witt_eval_clear_denominators [CharP (evaluation_index_type p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : WittCoordinateLift p (α ⊕ β) S) (h : IsUnit ((witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0))
    (h_loc_8005 : ∀ l, witt_vector_mv_polynomial_eval p K (x ∘ .inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ .inl) (num l))
    (A : AnalyticCoordinateData K n (α ⊕ β)) :
    ev K _ x A = localized_witt_eval p K n den hn (x ∘ .inl) h (ev K _ (sum_variables_witt_coordinate_lift p K n den num) A) := by
  set ψ := localized_witt_eval p K n den hn (x ∘ .inl) h
  have hme_109 : ∀ a, WittVector.truncate n (WittCoordinateLift.map ψ.toRingHom (mapped_polynomial_witt_lift p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : WittCoordinateLift.map ψ.toRingHom (mapped_polynomial_witt_lift p K n den) a =
        WittCoordinateLift.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (exists_universal_support_polynomial p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [WittCoordinateLift.map, mapped_polynomial_witt_lift, WittVector.map_coeff]
      exact localized_eval_algebra_map p K n den hn _ h _
    rw [e, truncate_eval_universal_witt]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) P)) =
      WittVector.truncate n (witt_vector_mv_polynomial_eval p K (x ∘ .inl) P) := fun P => by
    rw [map_witt_polynomial_eval_1]
    exact truncate_witt_eval_congr n _ _ hme_109 P
  have key : ∀ l, WittVector.truncate n (WittCoordinateLift.map ψ.toRingHom (sum_variables_witt_coordinate_lift p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact hme_109 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(distinguished_witt_unit p K n den)⁻¹) *
          WittVector.truncate n (witt_vector_mv_polynomial_eval p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(distinguished_witt_unit p K n den) : WittVector p (evaluation_index_type p K n den)) =
            witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : WittCoordinateLift.map ψ.toRingHom (sum_variables_witt_coordinate_lift p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(distinguished_witt_unit p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (witt_vector_mv_polynomial_eval p K (mapped_polynomial_witt_lift p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_loc_8005 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← eval_frobenius_scaling, ev_eq_of_truncate_eq n x (WittCoordinateLift.map ψ.toRingHom (sum_variables_witt_coordinate_lift p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem polynomial_coefficient_bound_holds_2 : polynomial_coefficient_bound_8 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_loc_8005 hA
  have hu : IsUnit ((witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (evaluation_index_type p K n den) :=
    (localized_witt_eval p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (evaluation_index_type p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have house_zero_2 : ev K _ (sum_variables_witt_coordinate_lift p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (analytic_coordinate_data p K n den))
      (ev K _ (sum_variables_witt_coordinate_lift p K n den num) A)
    have h1 := congrArg (localized_witt_eval p K n den hn _ hu) hrm
    rw [map_mul, ← witt_eval_clear_denominators p K n den num hn x hu h_loc_8005 A, hA, zero_mul, localized_eval_algebra_map] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h_loc_23187 h_loc_15670
  rw [witt_eval_clear_denominators p K n den num hn x' (isUnit_iff_ne_zero.mpr h_loc_23187) h_loc_15670 A, house_zero_2, map_zero]

end witt_complexity_transfer

open witt_complexity_transfer in
theorem witt_complexity_transfer_holds : witt_complexity_transfer := fun _ => polynomial_coefficient_bound_holds_2

end w_arith.FixedDegree_1
