module
public import P.ValuativeRankOneBounds_M87544
public import P.PolynomialMapOfCoefficients_M83552

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {ι : Type} {σ : ValuativeRankOneBounds} {R S : Type} [CommRing R] [CommRing S]

namespace ValuativeRankOneBounds

theorem eight_le_genus_bound (σ : ValuativeRankOneBounds) : 8 ≤ σ.eight_times_genus_sub_one := by
  have := σ.two_le
  unfold eight_times_genus_sub_one
  omega

theorem local_presentation_monic (x : σ.ChartCoefficientIndex → R) (c : σ.Γ) : (exists_local_hypersurface_presentation x c).Monic :=
  monic_bivariate_reconstruction _

theorem nat_degree_local_presentation [Nontrivial R] (x : σ.ChartCoefficientIndex → R) (c : σ.Γ) :
    (exists_local_hypersurface_presentation x c).natDegree = σ.eight_times_genus_sub_one :=
  nat_degree_bivariate_reconstruction _

theorem local_presentation_degree_condition (x : σ.ChartCoefficientIndex → R) (c : σ.Γ) : bivariate_total_degree_le_1 σ.eight_times_genus_sub_one (exists_local_hypersurface_presentation x c) :=
  bivariate_degree_bound _

theorem auxiliary_transform_degree_bound (x : σ.ChartCoefficientIndex → R) (c : σ.Γ) (s : σ.FilteredRationalSection) :
    bivariate_total_degree_le_1 (σ.wt s * σ.eight_times_genus_sub_one ^ 2) (auxiliary_variable_polynomial_transform x c s) :=
  reindex_preserves_degree_bound _

theorem hypersurface_map_eq (f : R →+* S) (x : σ.ChartCoefficientIndex → R) (c : σ.Γ) :
    exists_local_hypersurface_presentation (fun l => f (x l)) c = (exists_local_hypersurface_presentation x c).map (mapRingHom f) :=
  coordinate_polynomial_map f _

theorem map_auxiliary_transform (f : R →+* S) (x : σ.ChartCoefficientIndex → R) (c : σ.Γ) (s : σ.FilteredRationalSection) :
    auxiliary_variable_polynomial_transform (fun l => f (x l)) c s = (auxiliary_variable_polynomial_transform x c s).map (mapRingHom f) :=
  reconstruct_coefficients_map f _

theorem polynomial_coordinate_value_map (f : R →+* S) (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.polynomial_coordinate_value (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.polynomial_coordinate_value N c d q).map (mapRingHom f) :=
  map_coefficient_polynomial_1 f d q _ _ _

theorem bivariate_polynomial_map (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) :
    σ.bivariate_polynomial_1 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.bivariate_polynomial_1 G N c).map (mapRingHom f) := by
  rw [bivariate_polynomial_1, bivariate_polynomial_1, derivative_map, polynomial_coordinate_value_map]

theorem polynomial_family_map (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) (c : σ.Γ) :
    σ.bivariate_relation_1 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.bivariate_relation_1 G N c).map (mapRingHom f) :=
  scalar_extension_ternary_map f _ _ _

theorem ring_relation_of_reindex (j : σ.ChartCoefficientIndex → ι) (c : σ.Γ) : ring_relation_condition fun _ _ x => exists_local_hypersurface_presentation (fun l => x (j l)) c :=
  fun _ _ _ _ f x => hypersurface_map_eq f (fun l => x (j l)) c

theorem ring_relation_auxiliary_transform (j : σ.ChartCoefficientIndex → ι) (c : σ.Γ) (s : σ.FilteredRationalSection) :
    ring_relation_condition fun _ _ x => auxiliary_variable_polynomial_transform (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => map_auxiliary_transform f (fun l => x (j l)) c s

theorem polynomial_coordinate_relation {E : polynomial_family_type_1 ι} {N : σ.FilteredRationalSection → polynomial_family_type_1 ι} (hN : ∀ s, ring_relation_condition (N s))
    (hE : ring_relation_condition E) (c : σ.Γ) (d : ℕ) : ring_relation_condition fun R _ x => σ.polynomial_coordinate_value (fun s => N s R x) c d (E R x) :=
  ring_relation_condition.polynomial_map_of_coefficients hE (hN _) (hN _) (hN _) d

theorem bivariate_polynomial_relation {G : σ.Γ → polynomial_family_type_1 ι} {N : σ.FilteredRationalSection → polynomial_family_type_1 ι} (hG : ∀ c, ring_relation_condition (G c))
    (hN : ∀ s, ring_relation_condition (N s)) (c : σ.Γ) :
    ring_relation_condition fun R _ x => σ.bivariate_polynomial_1 (fun c => G c R x) (fun s => N s R x) c :=
  polynomial_coordinate_relation hN (hG c).derivative_coeff_bound c _

theorem polynomial_family_condition_53 {G : σ.Γ → polynomial_family_type_1 ι} {N : σ.FilteredRationalSection → polynomial_family_type_1 ι} (hG : ∀ c, ring_relation_condition (G c))
    (hN : ∀ s, ring_relation_condition (N s)) (c : σ.Γ) :
    ring_relation_condition fun R _ x => σ.bivariate_relation_1 (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).scalar_extension_ternary (hN _) (hN _)

theorem closed_chart_core (j : σ.ChartCoefficientIndex → ι) : Closed_1 fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, ring_relation_condition fun _ _ x => exists_local_hypersurface_presentation (fun l => x (j l)) c := ring_relation_of_reindex j
  have hN : ∀ s, ring_relation_condition fun _ _ x => section_polynomial (fun l => x (j l)) s := fun s => ring_relation_auxiliary_transform j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (exists_local_hypersurface_presentation (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => local_presentation_monic _ c
  have mem_adjoint_orbit_approximation_1 := bivariate_polynomial_relation hG hN
  have hwr := polynomial_family_condition_53 hG hN
  have irred := Closed_1.forall' fun c => Closed_1.linear_combination_size_bound (fun a q => j (.irred c a q)) fun a =>
    ((hG c).scalar_extension_ternary (hG c).derivative_coeff_bound (ring_relation_condition.indexed_bivariate_polynomial _ a)).submodule_limit_model_mod_by_monic (hG c) (hm c)
  have unit := Closed_1.forall' fun c => Closed_1.galois_prime_set_estimate (hG c)
    (((ring_relation_auxiliary_transform j c (σ.s c 0)).mul (ring_relation_condition.coordinate_reindex_condition fun q => j (.unit c q))).fg_adjoin_and_is_transcendence_basis
      ((hG c).derivative_coeff_bound.pow (4 * σ.eight_times_genus_sub_one + 1))) (hm c)
  have nonzero := Closed_1.forall' fun c => Closed_1.linear_combination_size_bound (α := Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (mem_adjoint_orbit_approximation_1 c)).submodule_limit_model_mod_by_monic (hG σ.subfield_degree_condition_holds_1) (hm σ.subfield_degree_condition_holds_1)
  have dvd_specialization_sub_const_mul := Closed_1.galois_prime_set_estimate (hG σ.subfield_degree_condition_holds_1)
    ((hN (σ.s σ.subfield_degree_condition_holds_1 1)).fg_adjoin_and_is_transcendence_basis (ring_relation_condition.ring_relation_add.mul (hN (σ.s σ.subfield_degree_condition_holds_1 0)))) (hm σ.subfield_degree_condition_holds_1)
  have invariant_siegel_family_mod := Closed_1.galois_prime_set_estimate (hG σ.subfield_degree_condition_holds_1)
    ((hN (σ.s σ.subfield_degree_condition_holds_1 2)).fg_adjoin_and_is_transcendence_basis (ring_relation_condition.ring_relation_mul.mul (hN (σ.s σ.subfield_degree_condition_holds_1 0)))) (hm σ.subfield_degree_condition_holds_1)
  have eqn := Closed_1.forall' fun c =>
    Closed_1.galois_prime_set_estimate (hG σ.subfield_degree_condition_holds_1) (polynomial_coordinate_relation hN (hG c) c σ.eight_times_genus_sub_one) (hm σ.subfield_degree_condition_holds_1)
  have transition := Closed_1.forall' fun c => Closed_1.forall' fun s => Closed_1.galois_prime_set_estimate (hG σ.subfield_degree_condition_holds_1)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.eight_times_genus_sub_one + 2)).mul ((mem_adjoint_orbit_approximation_1 c).pow σ.eight_times_genus_sub_one)).pow (σ.wt s))).fg_adjoin_and_is_transcendence_basis
      ((polynomial_coordinate_relation hN (ring_relation_auxiliary_transform j c s) c (σ.wt s * σ.eight_times_genus_sub_one ^ 2)).mul
        (((hwr c).mul ((hG σ.subfield_degree_condition_holds_1).derivative_coeff_bound.pow (σ.eight_times_genus_sub_one - 1))).pow (σ.wt s))))
    (hm σ.subfield_degree_condition_holds_1)
  have cover := Closed_1.forall' fun b => Closed_1.forall' fun i => Closed_1.galois_prime_set_estimate (hG σ.subfield_degree_condition_holds_1)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.eight_times_genus_sub_one + 1)).fg_adjoin_and_is_transcendence_basis (ring_relation_condition.pol_100 Finset.univ fun b' _ =>
      (polynomial_coordinate_relation hN (ring_relation_condition.coordinate_reindex_condition fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.eight_times_genus_sub_one + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (mem_adjoint_orbit_approximation_1 (σ.base b')))))
    (hm σ.subfield_degree_condition_holds_1)
  have inf := Closed_1.galois_prime_set_estimate (hG σ.subfield_degree_condition_holds_1) (((hN (σ.s (σ.base 1) 0)).pow 19).fg_adjoin_and_is_transcendence_basis
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.subfield_degree_condition_holds_1 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.subfield_degree_condition_holds_1 0)).pow 8).mul
        ((hG σ.subfield_degree_condition_holds_1).derivative_coeff_bound.pow (4 * σ.eight_times_genus_sub_one)))))) (hm σ.subfield_degree_condition_holds_1)
  refine (irred.eve_100 (unit.eve_100 (nonzero.eve_100 (dvd_specialization_sub_const_mul.eve_100 (invariant_siegel_family_mod.eve_100 (eqn.eve_100 (transition.eve_100
    (cover.eve_100 inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩ => ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩,
    fun ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩ => ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩⟩

theorem closed_field_embedding_condition {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.FilteredRationalSection) (j : σ.ChartCoefficientIndex → ι)
    (l : α → degree_polynomial_data d → ι) : Closed_1 fun _ _ x => independent_embedding_ranges (fun v => x (j v)) f fun a q => x (l a q) :=
  Closed_1.linear_combination_size_bound l fun a =>
    (ring_relation_auxiliary_transform j _ (f a)).submodule_limit_model_mod_by_monic (ring_relation_of_reindex j _) fun _ _ _ => local_presentation_monic _ _

theorem Core.map {x : σ.ChartCoefficientIndex → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (closed_chart_core (ι := σ.ChartCoefficientIndex) id).map f h

theorem independent_embedding_ranges.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.ChartCoefficientIndex → R} {e : α → σ.FilteredRationalSection}
    {L : α → degree_polynomial_data d → R} (h : independent_embedding_ranges x e L) (f : R →+* S) :
    independent_embedding_ranges (fun l => f (x l)) e fun a q => f (L a q) :=
  (closed_field_embedding_condition (ι := σ.ChartCoefficientIndex ⊕ α × degree_polynomial_data d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end ValuativeRankOneBounds

namespace PolynomialDegreeParameters

variable {β : PolynomialDegreeParameters σ}

private theorem degree_sum_monomials_lt (y : β.RootVariable → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem finite_family_polynomial_monic (y : β.RootVariable → R) : (finite_family_polynomial y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact degree_sum_monomials_lt y

theorem nat_degree_family_polynomial [Nontrivial R] (y : β.RootVariable → R) : (finite_family_polynomial y).natDegree = β.d := by
  rw [finite_family_polynomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_monomials_lt y

theorem finite_family_polynomial_map (f : R →+* S) (y : β.RootVariable → R) :
    finite_family_polynomial (fun l => f (y l)) = (finite_family_polynomial y).map f := by
  simp only [finite_family_polynomial, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem ring_relation_reindexed_polynomial (j : β.RootVariable → ι) : ring_relation_condition fun _ _ x => C (finite_family_polynomial fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, finite_family_polynomial_map]

private theorem ring_relation_sub_coeff (j : β.RootVariable → ι) (i : Fin β.r) :
    ring_relation_condition fun _ _ x => C (finite_family_polynomial (fun l => x (j l)) - C (fin_indexed_coefficient (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, finite_family_polynomial_map, Polynomial.map_C]
  rfl

private theorem derivative_family_polynomial (j : β.RootVariable → ι) :
    ring_relation_condition fun _ _ x => C (derivative (finite_family_polynomial fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, finite_family_polynomial_map, derivative_map]

theorem closed_polynomial_identity_witness (j : σ.ChartCoefficientIndex → ι) (j' : β.RootVariable → ι) :
    Closed_1 fun _ _ x => PolynomialIdentityWitness (fun l => x (j' l)) fun l => x (j l) := by
  have hG := ValuativeRankOneBounds.ring_relation_of_reindex j σ.subfield_degree_condition_holds_1
  have hN : ∀ s, ring_relation_condition fun _ _ x => ValuativeRankOneBounds.section_polynomial (fun l => x (j l)) s := fun s => ValuativeRankOneBounds.ring_relation_auxiliary_transform j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 fun l => x (j l)).Monic :=
    fun _ _ _ => ValuativeRankOneBounds.local_presentation_monic _ _
  have eta := Closed_1.galois_prime_set_estimate hG (((ring_relation_condition.witt_filtration_finset_prod Finset.univ fun i _ => ring_relation_sub_coeff j' i).mul
    ((hN (σ.s σ.subfield_degree_condition_holds_1 0)).pow β.m)).fg_adjoin_and_is_transcendence_basis
    ((hN β.eta).mul ((derivative_family_polynomial j').mul (hG.derivative_coeff_bound.pow σ.eight_times_genus_sub_one)))) hm
  have factor := Closed_1.forall' fun i => Closed_1.forall' fun e => Closed_1.galois_prime_set_estimate hG
    (((ring_relation_sub_coeff j' i).mul (hN (β.bot i e))).fg_adjoin_and_is_transcendence_basis ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have exists_integer_of_power_basis_exists_root := Closed_1.forall' fun i => Closed_1.galois_prime_set_estimate hG (((hN (σ.s σ.subfield_degree_condition_holds_1 0)).pow β.M).fg_adjoin_and_is_transcendence_basis
    (((ring_relation_sub_coeff j' i).mul (hN (β.fifth_inclusion i))).add (ring_relation_condition.pol_100 Finset.univ fun e _ =>
      (hN (β.exceptional_index_injection i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : Closed_1 fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (fin_indexed_coefficient (fun l => x (j' l)) a - fin_indexed_coefficient (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine Closed_1.forall' fun a => Closed_1.forall' fun b => ?_
    by_cases hab : a = b
    · exact (Closed_1.eval_mem_complexity_filtration 0 0).congr fun _ _ _ => by simp [hab]
    · refine (Closed_1.eval_mem_complexity_filtration ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, fin_indexed_coefficient]
  refine (eta.eve_100 (factor.eve_100 (exists_integer_of_power_basis_exists_root.eve_100 inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem PolynomialIdentityWitness.map {x : σ.ChartCoefficientIndex → R} {y : β.RootVariable → R} (h : PolynomialIdentityWitness y x) (f : R →+* S) :
    PolynomialIdentityWitness (fun l => f (y l)) fun l => f (x l) :=
  (closed_polynomial_identity_witness (ι := σ.ChartCoefficientIndex ⊕ β.RootVariable) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end PolynomialDegreeParameters

end w_arith.scalar_extension_condition_1
