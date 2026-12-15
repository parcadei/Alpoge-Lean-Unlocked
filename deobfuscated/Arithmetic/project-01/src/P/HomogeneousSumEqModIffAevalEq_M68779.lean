import P.NormKroneckerEqMul_M86950
import P.ExistsIntermediateFieldWithIndepGenera_M67169
import P.BoundedMono_M15703

set_option autoImplicit false
namespace ValuedPolynomialAlgebra.LocalPolynomialHeights
open MvPolynomial ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 ArithmeticPolynomials_5.C.PolynomialCoefficients_5 w_arith.V.EffectiveForm_1 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem hom_200 {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := box_integer_coordinates (growth_comp_le h) e le_rfl
theorem exceptional_mono {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : Exceptional_1 g t) (l : g ≤ g') : Exceptional_1 g' t :=
  h.imp fun _ u => ⟨u.1, bounded_mono_3 l u.2.1, u.2.2⟩
theorem invariant_siegel_family_mono_3 {g' : ℕ} (h : B.Inv_100 g y w) (l : g ≤ g') : B.Inv_100 g' y w := ⟨h.1, h.2.1.trans l, fun i => exceptional_mono (h.2.2 i) l⟩
theorem analytic_domain_of_eval_ne_zero (al : alg_of_size_of_invariant_siegel_quot) (h : B.Inv_100 g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : Bounded_1 g n)
    (b : Bounded_1 g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    AnalyticDomainData ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := polynomial_expression_bound_map_of_monomials w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
theorem bounded_of_bounded_factors {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, Bounded_1 g (n l)) (b : ∀ l, Bounded_1 g (m l)) (s : card σ ≤ g) :
    Bounded_1 (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (matrix_reduction_of_auxiliary_bounds o (fun μ => X (c μ)) n m) :=
  bounded_sub_succ (bounded_mul_add_bounds (a o) (bounded_mono_3 (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (bounded_sum_and_prod_3 fun μ =>
    bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_mono_3 (Nat.mul_le_mul_right _ s) (bounded_sum_and_prod_3 fun l => bounded_mul_add_bounds (bounded_mono_3 (Nat.mul_le_mul_right _ (μ l).is_le) (bounded_pow_of_bounded (a l) _))
      (bounded_mono_3 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (bounded_pow_of_bounded (b l) _))).2)).1)) (bounded_mul_add_bounds (b o) (bounded_mono_3
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (bounded_sum_and_prod_3 fun l => bounded_pow_of_bounded (b l) d).2))

theorem rational_specialization_bound (al : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (sp : valuative_field_condition_2) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.Inv_100 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (curve_point_vanishing_of_fiber_hypotheses : ∀ c, card (Z c) ≤ g) (evr_100 : ∀ a, Bounded_1 g (F a))
    (blm_100 : ∀ c l, Bounded_1 g (n c l) ∧ Bounded_1 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), RelativelyClosedPullbackField (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises_1 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, Specialises_1 w x → ¬Exceptional_1 (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.measure_singleton_eq_zero (le_iterate k g)
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun c => symplectic_comparison_of_auxiliary_bounds ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (curve_point_vanishing_of_fiber_hypotheses c)).trans
    (flat_local_transfer_1 1 0 ((a0 0 0).add (a0 0 0))), fun l => analytic_domain_of_eval_ne_zero al h g1 lam (blm_100 c l).1 (blm_100 c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.measure_singleton_eq_zero (hom_200 le_rfl)
  generalize T 30 (T 8 g) = d at bracket_quadratic_form_le d1
  choose t ht using fun c => exists_rational_polynomial_eval (bracket_quadratic_form_le c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.exists_exponential_counting_parameters).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, Bounded_1 g P → Bounded_1 g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => bounded_rename_of_bounded_1 b _, fun _ _ x mu P => aeval_rename_sum_map x mu _ _ P⟩
  obtain ⟨K, com_109, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, Bounded_1 (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * integral_and_residue_independent (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      flat_local_transfer_1 7 39 (((a0 _ _).add ((Le.add Le.exists_exponential_counting_parameters ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.exists_exponential_counting_parameters)
    refine ⟨fun c => matrix_reduction_of_auxiliary_bounds (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => bounded_mono_3 s
      (bounded_of_bounded_factors (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (blm_100 c l).1) (fun l => hr.1 _ (blm_100 c l).2) (curve_point_vanishing_of_fiber_hypotheses c)),
      fun Ω _ x mu c z => ?_⟩
    have := mapped_residue_identity (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, eval_renamed_homogeneous_polynomial] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (invariant_siegel_family_mono_3 h (le_iterate _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (curve_point_vanishing_of_fiber_hypotheses c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (flat_local_transfer_1 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [bounded_mono_3 (le_iterate _ _) (hr.1 _ (evr_100 none)), bounded_mono_3 (le_iterate _ _) (hr.1 _ (evr_100 (some a))), com_109 c]) (by
      rintro (_ | a | c) <;> simp only [eval_eq_quadratic_remainder, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := definable_formula_exists_arrays c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [eval_eq_quadratic_remainder, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := hom_200 le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := hom_200 le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos.trans l', fun i => det_102 _⟩,
    by positivity, flat_local_transfer_1 1 107 ((Le.measure_singleton_eq_zero (flat_local_transfer_1 3 39 d2)).mul (Le.measure_singleton_eq_zero (determinant_product_equations_of_pos.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (exceptional_mono ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => modular_family_discriminant_bound p (fun μ => (det_102 _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (curve_point_vanishing_of_fiber_hypotheses c)),
    fun p b => add_mul_pow_le_scaled_ceil_bound p (fun μ => (det_102 _).1) b this _⟩

end
end ValuedPolynomialAlgebra.LocalPolynomialHeights
