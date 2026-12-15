import P.AffineRelationSystem_M41489
import P.ExistsHomogeneousOfBoundedPolynomial_M16721
import P.WeierstrassInvariantsAndTorsionMem_M61655

set_option autoImplicit false
namespace ValuedPolynomialAlgebra.LocalPolynomialHeights
end ValuedPolynomialAlgebra.LocalPolynomialHeights
namespace AlgebraicCoordinates.LocalPolynomialHeights
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.LocalPolynomialHeights
export ValuedPolynomialAlgebra.LocalPolynomialHeights (map_aeval_int_1 map_aeval_sum_elim aeval_rename_sum_map ev eval_eq_quadratic_remainder eval_homogeneous_block eval_renamed_homogeneous_polynomial eval_chart_coordinate exists_monic_division_degree_bound det_map_div_columns integral_and_residue_independent exists_rational_polynomial_eval matrix_reduction_of_auxiliary_bounds mapped_residue_identity LocalAutomorphismCompatibility add_mul_pow_le_scaled_ceil_bound modular_family_discriminant_bound sup_chart_eq_and_ad_mem exists_pow_le_scaled_product exists_local_power_lower_bound hom_200 exceptional_mono invariant_siegel_family_mono_3 analytic_domain_of_eval_ne_zero bounded_of_bounded_factors rational_specialization_bound weight_add_degree_le exists_homogeneous_of_bounded_polynomial)
open MvPolynomial ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 ArithmeticPolynomials_5.C.PolynomialCoefficients_5 w_arith.V.EffectiveForm_1 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem up {E E' : Type} [Field E] [Field E'] (j : E →+* E') {a : E} {N : ℕ} (h : IsIntegral ℤ (N * a) ∧ ∀ v : InfinitePlace E, v a ≤ N) :
    IsIntegral ℤ (N * j a) ∧ ∀ v : InfinitePlace E', v (j a) ≤ N := ⟨by simpa using map_isIntegral_int j h.1, fun v => h.2 (v.comap j)⟩
theorem valuation_comap_specialization {σ L K E : Type} [Fintype σ] [Nonempty σ] [Field L] [Field K] [Field E] [NumberField E] (p : FinitePlace E) {O : ValuationSubring L}
    {f : K →+* L} {f' : E →+* L} (o : O.comap f' = LocalAutomorphismCompatibility p) {s : σ → K} {s' : σ → E} {ξ : K} {coordinate_values : E} {e : ℕ} (u : ∀ k, f' (s' k) = f (s k))
    (v : f' coordinate_values = f ξ) (h : sup_coordinate_valuation (O.comap f) s = (O.comap f).valuation ξ ^ e) : ⨆ k, p (s' k) = p coordinate_values ^ e := by
  have l : ∀ a b a' b', f' a' = f a → f' b' = f b → (O.comap f).valuation a ≤ (O.comap f).valuation b → p a' ≤ p b' := fun a b a' b' x y h => by
    rw [spanning_family_vanishing_criterion.residue_finrank_bound_of_degree, ← x, ← y, ← spanning_family_vanishing_criterion.residue_finrank_bound_of_degree, o] at h
    obtain ⟨t, e⟩ := ((LocalAutomorphismCompatibility p).valuation_le_iff _ _).1 h
    rw [← e, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) t.2
  replace v : f' (coordinate_values ^ e) = f (ξ ^ e) := by rw [map_pow, map_pow, v]
  rw [← map_pow] at h ⊢
  obtain ⟨k, -, m⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (O.comap f).valuation (s k)
  exact (ciSup_le fun j => l _ _ _ _ (u j) v ((Finset.le_sup (f := fun k => (O.comap f).valuation (s k)) (Finset.mem_univ j)).trans_eq h)).antisymm
    ((l _ _ _ _ v (u k) (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s' k)) k))
theorem finite_family_valuative_bound {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {w : κ → L}
    (al : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (sp : valuative_field_condition_2) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.Inv_100 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (curve_point_vanishing_of_fiber_hypotheses : ∀ c, card (Z c) ≤ g) (evr_100 : ∀ a, Bounded_1 g (F a))
    (blm_100 : ∀ c l, Bounded_1 g (n c l) ∧ Bounded_1 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), RelativelyClosedPullbackField (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises_1 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ (E' : Type) [Field E'] [NumberField E'] (j : E →+* E') (x : κ → E'),
      Specialises_1 w x → ¬Exceptional_1 (T 120 g) (x ∘ S) → ev x (j ∘ mu) (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x (j ∘ mu) (m c l) ≠ 0) →
        (∀ p : InfinitePlace E', (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) →
          1 ≤ N * p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c)))) ∧ ∀ p : FinitePlace E',
            (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) → p N ≤ p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c))) := by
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
    fun Ω _ j x e => (u Ω j x e).1.1, fun E' _ _ j x e z => ⟨fun i => z (exceptional_mono ((u E' j x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E' x (j ∘ mu) c i).1 ((u E' j x e).1.2 c)
  exact ⟨fun p b => modular_family_discriminant_bound p (fun μ => (up j (det_102 _)).2 p) b this (Nat.pow_le_pow_right d.succ_pos (curve_point_vanishing_of_fiber_hypotheses c)),
    fun p b => add_mul_pow_le_scaled_ceil_bound p (fun μ => (up j (det_102 _)).1) b this _⟩
theorem ht (al : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (lo : signed_level_compact_cover_criterion) (sp : valuative_field_condition_2) (derivative_transformed_section : scalar_extension_hypothesis) (projective_realization_bound : log_sum_bound_for_affine_relations) (ms : coordinate_height_bound_of_place_estimates) : weighted_degree_sequence_condition := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 bind_map_algebra_map normalized_inverse_data_of_eval bp f q0 weierstrass_invariants_and_torsion_mem
  classical
  simp only [eval_eq_quadratic_remainder] at f q0 weierstrass_invariants_and_torsion_mem
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := exists_homogeneous_of_bounded_polynomial al symplectic_comparison_of_auxiliary_bounds lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact analytic_domain_of_eval_ne_zero al h g1 lam ((bp a).1 i) normalized_inverse_data_of_eval q0
      simpa only [eval_chart_coordinate, map_one, div_one, elim_inr] using analytic_domain_of_eval_ne_zero al h g1 lam (bounded_rename_of_bounded_1 ((bp a).2 i) inl) (bounded_mono_3 g.zero_le bounded_one_1) (by simp))
  choose k₀ curve_point_bound_of_auxiliary_bounds using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    curve_point_bound_of_auxiliary_bounds ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (weierstrass_invariants_and_torsion_mem _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (hom_200 le_rfl).trans (weight_add_degree_le g)
  have polynomial_coordinate_error : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (le_iterate 8 g).trans ((le_iterate _ _).trans (le_iterate _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl polynomial_coordinate_error
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.measure_singleton_eq_zero (b.trans (le_iterate 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, Bounded_1 g P → Bounded_1 (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => bounded_mono_3 (polynomial_coordinate_error.trans (le_iterate _ _)) (bounded_rename_of_bounded_1 b _), fun x m P => aeval_rename_sum_map x m _ _ P⟩
  obtain ⟨point_direction_relation, valuation_level_ideal, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : ∃ point_direction_relation valuation_level_ideal : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, Bounded_1 (T 3 G) (point_direction_relation β) ∧ Bounded_1 (T 3 G) (valuation_level_ideal β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (point_direction_relation β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (valuation_level_ideal β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans polynomial_coordinate_error)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨bounded_rename_of_bounded_1 (bounded_mono_3 (flat_local_transfer_1 3 0 ((a0 _ t).mul
      ((Le.mul (Le.exists_exponential_counting_parameters (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (bounded_det fun a i => (block_diagonal_adjoint _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      bounded_rename_of_bounded_1 (bounded_mono_3 (flat_local_transfer_1 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (bounded_sum_and_prod_3 (c2 β)).2) _⟩, fun x m β => ⟨aeval_rename_sum_map x m _ _ _, aeval_rename_sum_map x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.measure_singleton_eq_zero (b.trans (le_iterate 3 G))
  have matrix_submodule_bound_combined : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.measure_singleton_eq_zero le_rfl
  have spe_100 := (a3 0 (show e ≤ G by omega)).mul (matrix_submodule_bound_combined 0)
  obtain ⟨first_factor_relation_of_product, total_degree_aeval_le_sq, t1, t2, integral_base_of_positive_level⟩ : ∃ (first_factor_relation_of_product : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (total_degree_aeval_le_sq : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, Bounded_1 (T 8 G) (first_factor_relation_of_product a β k)) ∧
      (∀ a β i, Bounded_1 (T 8 G) (total_degree_aeval_le_sq a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (valuation_level_ideal β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (total_degree_aeval_le_sq a β i) ≠ 0) ∧ ∀ k, ev x m (first_factor_relation_of_product a β k) / ev x m (total_degree_aeval_le_sq a β i) =
          (ev x m (point_direction_relation β) / ev x m (valuation_level_ideal β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => point_direction_relation β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => valuation_level_ideal β ^ e * ρ (p a i) ^ e, fun a β k =>
      bounded_mono_3 (flat_local_transfer_1 3 3 ((spe_100.add (a3 _ polynomial_coordinate_error)).add spe_100.mono)) (bounded_mul_add_bounds (bounded_mul_add_bounds (bounded_pow_of_bounded (derivation_coordinate_eq_sum β).1 e) (bounded_rename_of_bounded_1 ((bp a).2 k) _)) (bounded_pow_of_bounded (r1 normalized_inverse_data_of_eval) e)),
      fun a β i => bounded_mono_3 (flat_local_transfer_1 2 3 (spe_100.add spe_100)) (bounded_mul_add_bounds (bounded_pow_of_bounded (derivation_coordinate_eq_sum β).2 e) (bounded_pow_of_bounded (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, eval_chart_coordinate, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => exists_monic_division_degree_bound _ _ _ _ _⟩⟩
  have augmented_inverse_family := fun β => (integer_ring_criterion_of_saturation β).2.trans (congrArg₂ (· / ·) (deriv_eq_sub_base_value w _ β).1 (deriv_eq_sub_base_value w _ β).2).symm
  have eventually_eq_of_equal_invariants := fun β => div_ne_zero_iff.1 ((augmented_inverse_family β).symm.trans_ne (integer_ring_criterion_of_saturation β).1)
  obtain ⟨projection_bound_of_split_quotient, h_arg_8331, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ projection_bound_of_split_quotient h_arg_8331 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, Bounded_1 (T 8 G) (projection_bound_of_split_quotient b) ∧ Bounded_1 (T 8 G) (h_arg_8331 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (h_arg_8331 b) ≠ 0) ∧ ev x m (projection_bound_of_split_quotient b) / ev x m (h_arg_8331 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => bounded_mono_3 (g1.trans (polynomial_coordinate_error.trans (le_iterate 8 _))) (bounded_one_mv_polynomial_variable i)
    have b := bounded_mono_3 (T 8 G).zero_le (bounded_one_1 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, eval_homogeneous_block]
  have h_loc_11205 : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨fixed_subfield, f1, f2⟩ : ∃ fixed_subfield : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, Bounded_1 (T 8 G) fixed_subfield ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m fixed_subfield ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (point_direction_relation β) ≠ 0 ∧ ev x m (valuation_level_ideal β) ≠ 0 :=
    ⟨_, bounded_mono_3 (flat_local_transfer_1 3 3 (((matrix_submodule_bound_combined _).add (matrix_submodule_bound_combined _)).add ((a3 _ h_loc_11205).mul ((matrix_submodule_bound_combined _).add (matrix_submodule_bound_combined _)))))
      (bounded_mul_add_bounds (bounded_mul_add_bounds (r1 (bind_map_algebra_map none)) (r1 normalized_inverse_data_of_eval)) (bounded_sum_and_prod_3 fun β => bounded_mul_add_bounds (derivation_coordinate_eq_sum β).1 (derivation_coordinate_eq_sum β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, Bounded_1 g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨eq_zero_of_derivation_relation, map_zero _⟩]
  have h_mem_1339 : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E₀, _, _, m₀, N, ⟨d0, dl, N', n0, n', s1⟩, is_compatible_lie_extension, exists_symplectic_action_with_shift, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := finite_family_valuative_bound al symplectic_comparison_of_auxiliary_bounds sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim fixed_subfield fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (first_factor_relation_of_product _ none (k₀ c.1)) projection_bound_of_split_quotient) fun z => first_factor_relation_of_product _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (total_degree_aeval_le_sq _ none c.1.1.2) h_arg_8331) fun z => total_degree_aeval_le_sq _ z.1 c.1.1.2)
    (invariant_siegel_family_mono_3 h (polynomial_coordinate_error.trans (le_iterate _ _))) (g1.trans (polynomial_coordinate_error.trans (le_iterate _ _))) (h_mem_1339.trans (flat_local_transfer_1 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine flat_local_transfer_1 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans polynomial_coordinate_error)).mul Le.exists_exponential_counting_parameters).add Le.exists_exponential_counting_parameters))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact flat_local_transfer_1 2 0 (((a0 _ h_loc_11205).mul (a0 _ (by omega))).add Le.exists_exponential_counting_parameters)) (by
      rintro (_ | a | i)
      exacts [f1, bounded_mono_3 (box_integer_coordinates le_rfl) (r1 (bind_map_algebra_map (some a))), bounded_mono_3 (box_integer_coordinates le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, mixed_anticommutator_eq_scaled_delta, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, eventually_eq_of_equal_invariants⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(integral_base_of_positive_level _ _ _ _ _).1 (eventually_eq_of_equal_invariants _).2 i.2, (integral_base_of_positive_level _ _ _ _ _).1 (eventually_eq_of_equal_invariants _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (integral_base_of_positive_level _ _ _ _ _).1 (eventually_eq_of_equal_invariants _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := curve_point_bound_of_auxiliary_bounds i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (integral_base_of_positive_level w _ _ _ _).2, ← augmented_inverse_family] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (integral_base_of_positive_level w _ _ _ _).2, ← augmented_inverse_family, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds augmented_inverse_family eventually_eq_of_equal_invariants t1 t2 derivation_coordinate_eq_sum r1
  have τ : E₀ →+* base_field := (IsAlgClosed.lift : E₀ →ₐ[ℚ] base_field)
  refine ⟨τ ∘ m₀ ∘ inl, fun x y a => (r2 x (τ ∘ m₀) _).symm.trans (s2 _ τ x y (inl a)), fun K x H Δ transform_generated_degree H1 y z hx => ?_⟩
  have H0 := zero_le_one.trans H1
  have D1 : 1 ≤ Δ := (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos)
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K.F)))).trans transform_generated_degree
  have padic_field_derivation := zero_le_one.trans D1
  obtain ⟨E, _, _, σ, h_loc_12919, ξ, rfl, x1, lE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* base_field) (h_loc_12919 : E₀ →+* E) (ξ : κ → E),
      τ = σ.comp h_loc_12919 ∧ (∀ i, σ (ξ i) = algebraMap K.F base_field (x i)) ∧
        Module.finrank ℚ E + AlgebraicCoordinates_1.number_field_real_constant_1 E ≤ (T 2 (T 120 (T 8 G)) : ℕ) * Δ :=
    let ⟨E, a, b, c⟩ := derivative_transformed_section E₀ τ K _ Δ d0 dl transform_generated_degree
    ⟨E.F, inferInstance, inferInstance, algebraMap E.F base_field, τ.codRestrict E.F a, fun i => ⟨x i, b (x i).2⟩, rfl, fun _ => rfl, c⟩
  have deformed_anticommutator : ∀ [Algebra ℤ K.F] (P : MvPolynomial κ ℤ), σ (aeval ξ P) = algebraMap K.F base_field (aeval x P) := fun P => by rw [map_aeval_int_1, map_aeval_int_1, _root_.funext x1]
  have differential_criterion_of_chordal_bounds : ∀ {ι : Type} [Fintype ι] (a : ι → K.F) (b : ι → E), (∀ i, σ (b i) = algebraMap K.F base_field (a i)) → AlgebraicCoordinates_1.lie_hom_of_commutator a = AlgebraicCoordinates_1.lie_hom_of_commutator b := fun a b h =>
    (ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1 _ a).symm.trans ((congrArg affineHeight_1 (_root_.funext h).symm).trans (ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1 σ b))
  replace s1 := fun l => up h_loc_12919 (s1 l)
  replace s2 := s2 E h_loc_12919
  replace mul_vec_eq_zero_of_det_ne_zero := mul_vec_eq_zero_of_det_ne_zero E h_loc_12919
  obtain ⟨m, hm⟩ : ∃ m, h_loc_12919 ∘ m₀ = m := ⟨_, rfl⟩
  replace s1 : ∀ l, IsIntegral ℤ (N' * m l) ∧ ∀ v : InfinitePlace E, v (m l) ≤ N' := hm ▸ s1
  have mollify_support_and_fderiv : ∀ l, (minpoly ℚ (m l)).natDegree ≤ T 120 (T 8 G) := fun l => by
    rw [← hm]
    exact (congrArg Polynomial.natDegree (minpoly.algHom_eq h_loc_12919.toRatAlgHom h_loc_12919.injective (m₀ l))).trans_le ((minpoly.natDegree_le _).trans d0)
  rw [hm] at s2 mul_vec_eq_zero_of_det_ne_zero
  have cubic_parameter_bound : ∀ P, aeval (Sum.elim (fun i => (x i : base_field)) (σ.comp h_loc_12919 ∘ m₀ ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((map_aeval_sum_elim σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : base_field) from _root_.funext x1, ← hm]; rfl)).symm
  have delta_le_initial_mul_pow_two : ∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, ξ i] ≤ H := fun i => (differential_criterion_of_chordal_bounds _ _ (Fin.forall_fin_two.2 ⟨(map_one σ).trans (map_one _).symm, x1 i⟩)).ge.trans (hx i)
  replace y : Specialises_1 w ξ := fun P v => (map_eq_zero σ).1 ((@deformed_anticommutator (_) P).trans ((congrArg _ (y P v)).trans (map_zero _)))
  replace z : ¬Exceptional_1 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, (map_eq_zero (algebraMap K.F base_field)).1 (by
    rw [← aeval_rename, ← @deformed_anticommutator (_), aeval_rename, v, map_zero])⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := hom_200 le_rfl
  obtain ⟨v0, v1⟩ := mul_vec_eq_zero_of_det_ne_zero ξ y fun v => z (exceptional_mono v ((box_integer_coordinates l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [cubic_parameter_bound]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => cubic_parameter_bound (p a i), show affineHeight_1 (fun i => σ (ev ξ (m ∘ inl) (p a i))) = AlgebraicCoordinates_1.lie_hom_of_commutator fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((AlgebraicCoordinates_1.commutator_map_smul _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    differential_criterion_of_chordal_bounds (fun k => aeval x (s a k)) (fun k => aeval ξ (s a k)) fun k => deformed_anticommutator (s a k)]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((deriv_eq_sub_base_value ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [curve_point_vanishing_of_fiber_hypotheses]; exact eval_homogeneous_block _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (integral_base_of_positive_level ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (integral_base_of_positive_level ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => exists_pow_le_scaled_product γ P is_compatible_lie_extension (j := fun β => ev ξ m (point_direction_relation β) / ev ξ m (valuation_level_ideal β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, AlgebraicCoordinates_1.lie_hom_map_zero, mul_zero]
    exact add_nonneg (AlgebraicCoordinates_1.integer_invariant_nonneg _) (by positivity)
  obtain ⟨k, com_109⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (point_direction_relation β) / ev ξ m (valuation_level_ideal β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 is_compatible_lie_extension (Function.ne_iff.2 ⟨k, com_109⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (projective_realization_bound E _ _ _ (T 130 G) m (ξ ∘ S) u H _ N'
      (le_trans (b := G + G + (G + G)) (by omega) (flat_local_transfer_1 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl))))) lE (fun l => box_integer_coordinates ((mollify_support_and_fderiv l).trans l1)) n0
      (box_integer_coordinates (n'.trans l1)) s1 (fun β i => bounded_mono_3 (le_iterate _ _) (c2 β i)) H0 (fun i => delta_le_initial_mul_pow_two _) (fun v => z (exceptional_mono v ((hom_200 le_rfl).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (deriv_eq_sub_base_value ξ m β).1 (deriv_eq_sub_base_value ξ m β).2).trans (det_map_div_columns (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 com_109)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact exists_local_power_lower_bound γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨O, o⟩ := rational_matrix_subspace_power_bounds.specialization_comparison σ (LocalAutomorphismCompatibility P)
    obtain ⟨η, b⟩ := hβ (O.comap (algebraMap K.F base_field)) fun i b => ValuationSubring.mem_comap.2 (by
      rw [← x1]; exact (SetLike.ext_iff.1 o (ξ i)).2 (t ⟨i, b⟩))
    exact ⟨_, valuation_comap_specialization P o (fun k => deformed_anticommutator (s a k)) (deformed_anticommutator η) b⟩
  have evr_100 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => delta_le_initial_mul_pow_two i
  have blm_100 : T 30 (T 130 G) * T 2 (T 120 (T 8 G)) + 3 * N ≤ W g := (flat_local_transfer_1 2 161 (((Le.measure_singleton_eq_zero (hom_200 le_rfl)).mul (Le.measure_singleton_eq_zero (hom_200 l1))).add
    (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (box_integer_coordinates (exists_symplectic_action_with_shift.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at evr_100
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have def_100 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 blm_100) padic_field_derivation
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at def_100
  linarith only [evr_100, def_100, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) D1]

end
end AlgebraicCoordinates.LocalPolynomialHeights
