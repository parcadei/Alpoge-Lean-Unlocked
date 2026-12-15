import P.RadicalModuleHypotheses_M20782

set_option autoImplicit false
noncomputable section
open MvPolynomial Equiv Function
namespace ProjectiveVarieties_1
namespace differential_field_condition_1
variable {s N : ℕ} {L : Type} [Field L]

theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {σ R : Type} [CommRing R] (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem coeff_add_2 {σ R : Type} [CommRing R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : (p + q).coeff m = p.coeff m + q.coeff m := by simp
abbrev determinant_product_equations (s N : ℕ) : Type := Fin (s + 1) → Fin N →₀ ℕ
def exists_congruent_lift_of_small_coordinates (α : determinant_product_equations s N) : RelationTerm s N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => α q.1 q.2
def tendsto_coeff_sum_smul (α : determinant_product_equations s N) : Fin s × Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => α q.1.succ q.2
theorem exists_multiplicity_lift (γ : RelationTerm s N →₀ ℕ) : ∃ α, exists_congruent_lift_of_small_coordinates α = γ :=
  ⟨fun l => Finsupp.equivFunOnFinite.symm fun i => γ (l, i), Finsupp.ext fun _ => rfl⟩
theorem selector_eq_iff_eventually_eq (α α' : determinant_product_equations s N) : exists_congruent_lift_of_small_coordinates α = exists_congruent_lift_of_small_coordinates α' ↔ tendsto_coeff_sum_smul α = tendsto_coeff_sum_smul α' ∧ α 0 = α' 0 :=
  ⟨fun h => ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩,
    fun h => Finsupp.ext fun q => Fin.cases (motive := fun l => α l q.2 = α' l q.2) (DFunLike.congr_fun h.2 q.2)
      (fun l => DFunLike.congr_fun h.1 (l, q.2)) q.1⟩
def ev (F : matrix_coordinate_polynomial s N L) : MvPolynomial (Fin s × Fin N) (is_polynomial_map N L) :=
  eval₂ (C.comp C) (fun q : RelationTerm s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F
theorem eval_mem_complexity_filtration_1 (α : determinant_product_equations s N) (c : L) : ev (monomial (exists_congruent_lift_of_small_coordinates α) c) = monomial (tendsto_coeff_sum_smul α) (monomial (α 0) c) := by
  rw [ev, eval₂_monomial, monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    Fin.prod_univ_succ, Fintype.prod_prod_type, map_mul, map_prod, mul_assoc]
  simp only [map_pow]
  rfl
theorem co (F : matrix_coordinate_polynomial s N L) (α : determinant_product_equations s N) : ((ev F).coeff (tendsto_coeff_sum_smul α)).coeff (α 0) = F.coeff (exists_congruent_lift_of_small_coordinates α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial γ c =>
    obtain ⟨β, rfl⟩ := exists_multiplicity_lift γ
    rw [eval_mem_complexity_filtration_1, coeff_monomial, coeff_monomial]
    by_cases h : tendsto_coeff_sum_smul β = tendsto_coeff_sum_smul α
    · simp only [if_pos h, coeff_monomial, selector_eq_iff_eventually_eq, h, true_and, if_true]
    · simp only [selector_eq_iff_eventually_eq, h, false_and, if_false, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  | add p q a b => rw [show ev (p + q) = ev p + ev q from eval₂_add _ _, coeff_add_2, coeff_add_2, coeff_add_2, a, b]

def is_dependent_over_set (T : determinant_product_equations s N → L) : Prop := ∀ α (π : Perm (Fin (s + 1))), T (α ∘ π) = ((Perm.sign π : ℤ) : L) * T α
def EvenHeightInequalities (V : Submodule L (is_polynomial_map N L)) (T : determinant_product_equations s N → L) (l : Fin (s + 1)) : Prop := ∀ α, ∃ f ∈ V, ∀ a, f.coeff a = T (update α l a)

theorem exists_bounded_projective_scaling {F : matrix_coordinate_polynomial s N L} (h : ∀ π : Perm (Fin (s + 1)), rename (Prod.map π id) F = Perm.sign π • F) : is_dependent_over_set fun α => F.coeff (exists_congruent_lift_of_small_coordinates α) := by
  intro α π
  have i : Injective (Prod.map π id : RelationTerm s N → RelationTerm s N) := π.injective.prodMap injective_id
  have e : (exists_congruent_lift_of_small_coordinates (α ∘ π)).mapDomain (Prod.map π id) = exists_congruent_lift_of_small_coordinates α := Finsupp.ext fun q => by
    obtain ⟨l, j⟩ := q
    obtain ⟨l, rfl⟩ := π.surjective l
    exact Finsupp.mapDomain_apply_of_injective i (exists_congruent_lift_of_small_coordinates (α ∘ π)) (l, j)
  have := coeff_rename_mapDomain _ i F (exists_congruent_lift_of_small_coordinates (α ∘ π))
  rw [e, h] at this
  show F.coeff _ = _ * F.coeff _
  rw [← this]
  rcases Int.units_eq_one_or (Perm.sign π) with k | k <;> simp [k]
theorem update_action_intertwines_projection {d : ℕ} {F : matrix_coordinate_polynomial s N L} (m : matrix_polynomial_degree_bound d F) {V : Submodule L (is_polynomial_map N L)} (h : ∀ β, exists_ratio_generators d F β ∈ V) :
    EvenHeightInequalities V (fun α => F.coeff (exists_congruent_lift_of_small_coordinates α)) 0 := fun α => by
  have e : ∀ a, ((ev F).coeff (tendsto_coeff_sum_smul α)).coeff a = F.coeff (exists_congruent_lift_of_small_coordinates (update α 0 a)) := fun a => by
    have t : tendsto_coeff_sum_smul (update α 0 a) = tendsto_coeff_sum_smul α := Finsupp.ext fun q => DFunLike.congr_fun (update_of_ne (Fin.succ_ne_zero q.1) a α) q.2
    rw [← co, t, update_self]
  refine ⟨_, ?_, e⟩
  by_cases z : (ev F).coeff (tendsto_coeff_sum_smul α) = 0
  · rw [z]; exact zero_mem _
  obtain ⟨a, ha⟩ := ne_zero_iff.1 z
  rw [e] at ha
  have k := (Finset.mem_filter.1 (m (mem_support_iff.2 ha))).2
  refine h ⟨tendsto_coeff_sum_smul α, Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => (show ∑ i, tendsto_coeff_sum_smul α (l, i) = d from (Finset.sum_congr rfl fun i _ =>
    (DFunLike.congr_fun (update_of_ne (Fin.succ_ne_zero l) a α) i).symm).trans (k l.succ))]
  simp
variable {V : Submodule L (is_polynomial_map N L)} {T : determinant_product_equations s N → L}
theorem height_estimate_of_quartic_duplication (a : is_dependent_over_set T) (h : EvenHeightInequalities V T 0) (l : Fin (s + 1)) : EvenHeightInequalities V T l := fun α => by
  obtain ⟨f, hf, e⟩ := h (α ∘ swap 0 l)
  refine ⟨_, V.smul_mem ((Perm.sign (swap 0 l) : ℤ) : L) hf, fun x => ?_⟩
  rw [coeff_smul, e, smul_eq_mul, ← a]
  congr 1
  funext y
  by_cases k : y = l
  · rw [k, comp_apply, swap_apply_right, update_self, update_self]
  · rw [update_of_ne k, comp_apply, update_of_ne fun e => k ((swap 0 l).injective (e.trans (swap_apply_right 0 l).symm)),
      comp_apply, swap_apply_self]
theorem rep [CharZero L] (a : is_dependent_over_set T) {α : determinant_product_equations s N} {i j : Fin (s + 1)} (e : α i = α j) (n : i ≠ j) : T α = 0 := by
  have h := a α (swap i j)
  rw [show α ∘ swap i j = α from funext (apply_swap_eq_self e), Perm.sign_swap n] at h
  have h2 : T α = -T α := h.trans (by simp)
  exact (mul_eq_zero.1 (show (2 : L) * T α = 0 by linear_combination h2)).resolve_left two_ne_zero
theorem lift_unique_of_jacobian [CharZero L] (a : is_dependent_over_set T) (h : EvenHeightInequalities V T 0) {α₀ : determinant_product_equations s N} (z : ∀ f ∈ V, (∀ j, f.coeff (α₀ j) = 0) → f = 0) (t : T α₀ = 0)
    (α : determinant_product_equations s N) : T α = 0 := by
  have : ∀ S : Finset (Fin (s + 1)), ∀ α : determinant_product_equations s N, (∀ l ∉ S, ∃ j, α l = α₀ j) → T α = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro α k
      choose σ hσ using fun l => k l (Finset.notMem_empty l)
      by_cases i : Injective σ
      · rw [show α = α₀ ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.1 i) from funext hσ, a, t, mul_zero]
      · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 i
        exact rep a (by rw [hσ, hσ, e]) n
    | insert l S _ ih =>
      intro α k
      obtain ⟨f, hf, e⟩ := height_estimate_of_quartic_duplication a h l α
      have := z f hf fun j => (e _).trans (ih _ fun l' n => by
        by_cases c : l' = l
        · exact ⟨j, by rw [c, update_self]⟩
        · rw [update_of_ne c]
          exact k l' fun m => (Finset.mem_insert.1 m).elim c n)
      rw [← update_eq_self l α, ← e, this, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  exact this Finset.univ α fun l n => (n (Finset.mem_univ l)).elim
theorem frobenius_semilinear_generation [FiniteDimensional L V] (r : Module.finrank L V ≤ s + 1) {α₀ : determinant_product_equations s N} {G : Fin (s + 1) → is_polynomial_map N L} (m : ∀ j, G j ∈ V)
    {t : Fin (s + 1) → L} (t0 : ∀ j, t j ≠ 0) (e : ∀ j l, (G j).coeff (α₀ l) = if j = l then t j else 0) :
    Submodule.span L (Set.range G) = V ∧ ∀ f ∈ V, (∀ j, f.coeff (α₀ j) = 0) → f = 0 := by
  have c : ∀ g : Fin (s + 1) → L, (∀ l, (∑ j, g j • G j).coeff (α₀ l) = 0) → ∀ l, g l = 0 := fun g h l => by
    have := h l
    simp only [coeff_sum, coeff_smul, e, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_right (t0 l)
  have li : LinearIndependent L G := Fintype.linearIndependent_iff.2 fun g h => c g fun l => by rw [h, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have q : Submodule.span L (Set.range G) = V := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 m))
    (by rw [finrank_span_eq_card li, Fintype.card_fin]; exact r)
  refine ⟨q, fun f hf h => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (q.ge hf)
  exact Finset.sum_eq_zero fun j _ => by rw [c g h j, zero_smul]
end differential_field_condition_1
open differential_field_condition_1

theorem chart_polynomial_of_radical_module : RadicalModuleHypotheses → chart_polynomial_condition_1 := by
  intro K s N n d a b L _ _ F h
  have mem : ∀ f, f ∈ Submodule.span L (Set.range (exists_ratio_generators d F)) ↔ f ∈ eval_eq_zero_of_mapped_theta_vanishing d F ∧ f.IsHomogeneous d := fun f =>
    ⟨fun m => (Submodule.span_le (p := (eval_eq_zero_of_mapped_theta_vanishing d F).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L d)).2 (Set.range_subset_iff.2 fun β =>
      ⟨(K.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩), h.nice.1.1 β⟩) m, fun m => h.nice.2.2.2 f m.1 m.2⟩
  have fd := FiniteDimensional.span_of_finite L (Set.finite_range (exists_ratio_generators d F))
  have a1 := exists_bounded_projective_scaling h.alt
  have s1 := update_action_intertwines_projection h.multiadditive_extension (V := Submodule.span L (Set.range (exists_ratio_generators d F))) fun β => Submodule.subset_span ⟨β, rfl⟩
  have rk := h.rank
  generalize Submodule.span L (Set.range (exists_ratio_generators d F)) = V at mem fd s1 rk
  obtain ⟨γ, t0⟩ := ne_zero_iff.1 h.ne
  obtain ⟨α₀, rfl⟩ := exists_multiplicity_lift γ
  choose G mG h_loc_16674 using fun l => height_estimate_of_quartic_duplication a1 s1 l α₀
  have e : ∀ j l, (G j).coeff (α₀ l) = if j = l then F.coeff (exists_congruent_lift_of_small_coordinates α₀) else 0 := fun j l => by
    rw [h_loc_16674]
    split_ifs with c
    · rw [c, update_eq_self]
    · exact rep a1 (by rw [update_self, update_of_ne (Ne.symm c)]) c
  obtain ⟨q, z⟩ := frobenius_semilinear_generation rk mG (fun _ => t0) e
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, -, closed_pair_orbit_bound, mul_vec_mem, -⟩ := K.analytic_germ_comparison_1 s N d L G fun j => ((mem _).1 (mG j)).2
  have a2 := exists_bounded_projective_scaling p2
  have s2 := update_action_intertwines_projection p1 (V := V) fun β => q.le (projection_eq_of_bracket_eq_zero β)
  have u := lift_unique_of_jacobian (T := fun α => F.coeff (exists_congruent_lift_of_small_coordinates α₀) * (analytic_germ_comparison_1 G).coeff (exists_congruent_lift_of_small_coordinates α) - (analytic_germ_comparison_1 G).coeff (exists_congruent_lift_of_small_coordinates α₀) * F.coeff (exists_congruent_lift_of_small_coordinates α))
    (fun α π => by have x := a1 α π; have y := a2 α π; beta_reduce at x y ⊢; rw [x, y]; ring)
    (fun α => by
      obtain ⟨f, hf, x⟩ := s1 α
      obtain ⟨g, hg, y⟩ := s2 α
      exact ⟨_, sub_mem (V.smul_mem (F.coeff (exists_congruent_lift_of_small_coordinates α₀)) hg) (V.smul_mem ((analytic_germ_comparison_1 G).coeff (exists_congruent_lift_of_small_coordinates α₀)) hf), fun a => by
        rw [coeff_sub, coeff_smul, coeff_smul, x, y]; rfl⟩) z (by ring)
  have t1 : (analytic_germ_comparison_1 G).coeff (exists_congruent_lift_of_small_coordinates α₀) ≠ 0 := fun k => by
    obtain ⟨γ, hγ⟩ := closed_pair_orbit_bound α₀
    obtain ⟨β, rfl⟩ := exists_multiplicity_lift γ
    have := u β
    rw [show (Matrix.of fun j l => (G j).coeff (α₀ l)) = Matrix.diagonal fun _ => F.coeff (exists_congruent_lift_of_small_coordinates α₀) from Matrix.ext e, Matrix.det_diagonal] at hγ
    rw [k, zero_mul, sub_zero, hγ] at this
    exact mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun _ _ => t0) this
  obtain ⟨c, c0, c1⟩ : ∃ c : Fin (s + 1) → L, (∀ j, c j ≠ 0) ∧ ∏ j, c j = F.coeff (exists_congruent_lift_of_small_coordinates α₀) / (analytic_germ_comparison_1 G).coeff (exists_congruent_lift_of_small_coordinates α₀) :=
    ⟨Fin.cons (F.coeff (exists_congruent_lift_of_small_coordinates α₀) / (analytic_germ_comparison_1 G).coeff (exists_congruent_lift_of_small_coordinates α₀)) fun _ => 1, Fin.cases (div_ne_zero t0 t1) fun _ => one_ne_zero,
      by simp [Fin.prod_univ_succ]⟩
  have p := mul_vec_mem (Matrix.diagonal c)
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.det_diagonal, c1] at p
  refine ⟨fun j => c j • G j, MvPolynomial.ext _ _ fun γ => ?_, fun f => ?_⟩
  · obtain ⟨β, rfl⟩ := exists_multiplicity_lift γ
    rw [p, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff t1]
    linear_combination -(u β)
  · rw [(frobenius_semilinear_generation rk (fun j => V.smul_mem (c j) (mG j)) (fun j => mul_ne_zero (c0 j) t0) fun j l => by
      rw [coeff_smul, e, smul_eq_mul, mul_ite, mul_zero]).1]
    exact mem f
end ProjectiveVarieties_1
