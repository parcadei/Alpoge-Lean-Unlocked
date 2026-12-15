import P.ExistsRatioGenerators_M51359

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.integral_matrix_relation_1
open SiegelGeometry is_admissible_matrix is_admissible_matrix.period_block_projection MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (E)
attribute [local irreducible] PolynomialMatrix_4.E

theorem exists_bounded_integral_realization (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (symmetric_shear_conjugation : F.frame_zilber_pink_height_bound) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {κ : Type} [Fintype κ] {j R v e w : ℕ} (h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, matrix_function_bound e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (curve_point_vanishing_of_fiber_hypotheses : 1 + (v + 1) * e ≤ R) (integer_ring_criterion_of_saturation : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ PolarizedPeriodData (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => eval_eq_sum_bounded_monomials (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have submodule_size_bound := countable_algebraic_closure (K := F.Alg_100) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : exists_countable_algebraic_closure F.Alg_100 (Set.range t ∪ Set.range u) = K at submodule_size_bound
  have h_loc_19056 : IsAlgClosed K := hK ▸ inferInstance
  have conjugate_field_at : ∀ c, t c ∈ K := fun c => hK ▸ mem_closure_of_mem_1 (Or.inl ⟨c, rfl⟩)
  have submodule_rank_bound : ∀ c, u c ∈ K := fun c => hK ▸ mem_closure_of_mem_1 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 submodule_size_bound).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases geometric_reduction_of_coordinate_realization g_of_lefschetz_and_symmetric_operators symmetric_shear_conjugation h_loc_15100 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, map_ring_bifiltration_exp_mul_exp⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have zero_free_polydisc_iff_ring_bifiltration := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ mixed_anticommutator_eq_scaled_delta y2 => by
      rw [ev]; exact f1 _ ρ mixed_anticommutator_eq_scaled_delta (by rintro (i | i); exacts [i.elim, y2 i])
    exact exists_nonzero_homogeneous_relation (f := rename (Sum.elim Empty.elim id) G) (fun z => map_ring_bifiltration_exp_mul_exp (by rw [← ev, z, map_zero]))
      ⟨zero_free_polydisc_iff_ring_bifiltration.1, fun m => by exact_mod_cast zero_free_polydisc_iff_ring_bifiltration.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (mem_of_is_algebraic (is_algebraic_of_specialized_root_1 (indexed_substitution_condition.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (indexed_substitution_condition.exists_complex_lattice_realization _).mul (indexed_substitution_condition.exists_complex_lattice_realization _))
        submodule_rank_bound (t := x) ((valuation_sum_monomials_le_one _ _).trans ((ev _).trans f2)) fun y => z ((valuation_sum_monomials_le_one _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : exists_countable_algebraic_closure K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have galois_integral_label : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ mem_closure_of_mem_1 ⟨.inl o, rfl⟩
  have period_pair_function : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine mem_of_is_algebraic (is_algebraic_of_specialized_root_1 (indexed_substitution_condition.pol_100 Finset.univ fun m => (indexed_substitution_condition.const (bL (some (c, m)))).mul
      (indexed_substitution_condition.witt_filtration_finset_prod Finset.univ fun o => indexed_substitution_pow (indexed_substitution_condition.exists_complex_lattice_realization o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ mem_closure_of_mem_1 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (SmoothHypersurfaces_1.pol_100 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inl (some (c, m))))).mul
        (complex_function_degree_condition.witt_filtration_finset_prod Finset.univ fun o : Option (Fin v) => (complex_function_degree_condition.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact complex_function_degree_condition.exists_complex_lattice_realization _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using curve_point_vanishing_of_fiber_hypotheses)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (indexed_substitution_condition.pol_100 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (indexed_substitution_condition.exists_complex_lattice_realization (Sum.inr (Sum.inl (some (c, m))))).mul
        (indexed_substitution_condition.witt_filtration_finset_prod Finset.univ fun o : Option (Fin v) => indexed_substitution_pow (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [indexed_substitution_condition.const (conjugate_field_at c), indexed_substitution_condition.exists_complex_lattice_realization _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (SmoothHypersurfaces_1.fg_adjoin_and_is_transcendence_basis ((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inl (Sum.inr l))).mono (by omega)) (((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inl none))).mul
        (complex_function_degree_condition.witt_filtration_finset_prod Finset.univ fun i => complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using integer_ring_criterion_of_saturation)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => period_pair_function i _)
  rw [← hL] at mem
  have := elliptic_relation_descent h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end ArithmeticAlgebra.integral_matrix_relation_1
