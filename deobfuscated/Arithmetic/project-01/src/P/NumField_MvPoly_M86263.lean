import P.ExistsHomogeneousOfBoundedPolynomial_M16721

set_option autoImplicit false
namespace ValuedPolynomialAlgebra.LocalPolynomialHeights
open MvPolynomial ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 ArithmeticPolynomials_5.C.PolynomialCoefficients_5 w_arith.V.EffectiveForm_1 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem ht (al : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (lo : signed_level_compact_cover_criterion) (sp : valuative_field_condition_2) (projective_realization_bound : log_sum_bound_for_affine_relations) (ms : coordinate_height_bound_of_place_estimates) : weighted_degree_sequence_condition := by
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
  obtain ⟨E, _, _, m, N, s1, is_compatible_lie_extension, exists_symplectic_action_with_shift, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := rational_specialization_bound al symplectic_comparison_of_auxiliary_bounds sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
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
  have σ : E →+* base_field := (IsAlgClosed.lift : E →ₐ[ℚ] base_field)
  refine ⟨σ ∘ m ∘ inl, fun x y a => (r2 x (σ ∘ m) _).symm.trans (s2 _ σ x y (inl a)), fun x H y z hx => ?_⟩
  obtain ⟨ξ, x1, deformed_anticommutator⟩ : ∃ ξ : κ → E, (∀ i, (x i : E) = ξ i) ∧ ∀ P : MvPolynomial κ ℤ, ((aeval x P : ℚ) : E) = aeval ξ P :=
    ⟨_, fun _ => rfl, map_aeval_int_1 (Rat.castHom E) x⟩
  have cubic_parameter_bound : ∀ P, aeval (Sum.elim (fun i => (x i : base_field)) (σ ∘ m ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((map_aeval_sum_elim σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : base_field) from _root_.funext fun i => (congrArg σ (x1 i)).symm.trans (map_ratCast σ _)]; rfl)).symm
  have delta_le_initial_mul_pow_two : ∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, ξ i] ≤ H := fun i => ((congrArg AlgebraicCoordinates_1.lie_hom_of_commutator (_root_.funext (Fin.forall_fin_two.2
    ⟨(map_one _).symm, (x1 i).symm⟩))).trans (AlgebraicCoordinates_1.map_ad_intertwiner (Rat.castHom E) ![1, x i])).trans_le (hx i)
  have H0 := (AlgebraicCoordinates_1.integer_invariant_nonneg _).trans (hx (S 0))
  replace y : Specialises_1 w ξ := fun P v => by rw [← deformed_anticommutator, y P v, Rat.cast_zero]
  replace z : ¬Exceptional_1 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, by
    rwa [← aeval_rename, ← deformed_anticommutator, Rat.cast_eq_zero, aeval_rename] at v⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := hom_200 le_rfl
  obtain ⟨v0, v1⟩ := mul_vec_eq_zero_of_det_ne_zero ξ y fun v => z (exceptional_mono v ((box_integer_coordinates l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [cubic_parameter_bound]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => cubic_parameter_bound (p a i), show affineHeight_1 (fun i => σ (ev ξ (m ∘ inl) (p a i))) = AlgebraicCoordinates_1.lie_hom_of_commutator fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((AlgebraicCoordinates_1.commutator_map_smul _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    show AlgebraicCoordinates_1.lie_hom_of_commutator (fun k => aeval x (s a k)) = AlgebraicCoordinates_1.lie_hom_of_commutator fun k => aeval ξ (s a k) from
      (AlgebraicCoordinates_1.map_ad_intertwiner (Rat.castHom E) _).symm.trans (congrArg _ (_root_.funext fun k => deformed_anticommutator (s a k)))]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((deriv_eq_sub_base_value ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [curve_point_vanishing_of_fiber_hypotheses]; exact eval_homogeneous_block _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 E (.id E) ξ y (inr ⟨a, i⟩))⟩, b) (by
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
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (projective_realization_bound E _ _ _ _ m (ξ ∘ S) u H
      (le_trans (b := G + G + (G + G)) (by omega) ((flat_local_transfer_1 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl)))).trans (le_iterate 120 (T 8 G)))) s1 (fun β i => bounded_mono_3 ((le_iterate _ _).trans (le_iterate _ _)) (c2 β i)) H0
      (fun i => delta_le_initial_mul_pow_two _) (fun v => z (exceptional_mono v ((hom_200 l1).trans wl))) _ _ (fun _ _ => rfl) fun β =>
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
    obtain ⟨η, b⟩ := hβ ((LocalAutomorphismCompatibility P).comap (Rat.castHom E)) fun i b => (congrArg P (x1 i)).trans_le (t ⟨i, b⟩)
    exact ⟨η, by simpa only [deformed_anticommutator] using sup_chart_eq_and_ad_mem P (fun _ => Iff.rfl) b⟩
  have evr_100 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => delta_le_initial_mul_pow_two i
  have blm_100 : T 30 (T 120 (T 8 G)) + 3 * N ≤ W g := (flat_local_transfer_1 2 160 ((Le.measure_singleton_eq_zero (hom_200 l1)).add
    (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (box_integer_coordinates (exists_symplectic_action_with_shift.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at evr_100
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have def_100 := (Nat.cast_le (α := ℝ)).2 blm_100
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at def_100
  linarith only [evr_100, def_100]

end
end ValuedPolynomialAlgebra.LocalPolynomialHeights
