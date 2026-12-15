import P.UniformHypersurfaceHypotheses_M11232

open Matrix Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
namespace ProjectiveVarieties_1.K
namespace ValuationAbsoluteValue
section
variable {L ι : Type} [Field L] {v : AbsoluteValue L ℝ}
theorem valuation_sum_le_bound (nonarchimedean_sum_le_one_mul : IsNonarchimedean v) {s : Finset ι} {f : ι → L} {B : ℝ} (constantZero_1 : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun x => v x ≤ B) (fun a b p q => (nonarchimedean_sum_le_one_mul a b).trans (max_le p q)) (by simpa using constantZero_1) h
theorem valuation_int_unit (u : ℤˣ) : v ((u : ℤ) : L) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
variable [Fintype ι] [DecidableEq ι]
theorem nonarchimedean_det_le_prod (nonarchimedean_sum_le_one_mul : IsNonarchimedean v) {A : Matrix ι ι L} {t : ι → ℝ} (h : ∀ i j, v (A i j) ≤ t j) : v A.det ≤ ∏ j, t j := by
  rw [det_apply']
  refine valuation_sum_le_bound nonarchimedean_sum_le_one_mul (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ _ => ?_
  rw [map_mul, valuation_int_unit, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => h _ j
theorem witt_matrix_residue_comparison (A : Matrix ι ι L) : isi_100 v A = v A.det := by
  have : Nonempty (ι → ι) := ⟨id⟩
  refine le_antisymm (ciSup_le fun I => ?_) (le_ciSup (f := fun I : ι → ι => v (A.submatrix I id).det) (Finite.bddAbove_range _) id)
  by_cases h : Function.Injective I
  · exact ((congrArg v (det_permute (Equiv.ofBijective I (Finite.injective_iff_bijective.1 h)) A)).trans (by rw [map_mul, valuation_int_unit, one_mul])).le
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
  rw [det_zero_of_row_eq n (funext fun j => by simp [e]), map_zero]
  exact v.nonneg _
end
theorem value_direct_sum_ge_log_card (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {r : ℕ} (tendsto_inv_pow_at_top_zero : 0 < r) {Ω : IntermediateField k E} {y : Fin r → E}
    {D : Fin r → Derivation Ω E E} (f : OrthogonalTripotentDecomposition y D) (η : Derivation k E E) (h : ∀ a ∈ Ω, η a = 0) (a : E) : η a = ∑ j, η (y j) * D j a := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let δ : Derivation Ω E E := .mk' ⟨η.toLinearMap.toAddHom, fun c x => by
    change η (c.1 * x) = c.1 * η x
    rw [η.leibniz, h c c.2, smul_zero, add_zero, smul_eq_mul]⟩ η.leibniz
  have e (x) : (δ - ∑ j, η (y j) • D j) x = η x - ∑ j, η (y j) * D j x := by
    rw [Derivation.sub_apply, ← Derivation.coeFnAddMonoidHom_apply (∑ j, η (y j) • D j), map_sum, Finset.sum_apply]
    rfl
  have := (exists_homogeneous_of_bounded_polynomial Ω E f.fg (Fin r) y f.tb).1.unique (⟨f.fg, f.tb, fun i j => by rw [Derivation.add_apply, e]; simp [f.dual]⟩ : OrthogonalTripotentDecomposition y fun i => D i + (δ - ∑ j, η (y j) • D j)) f
  rw [← sub_eq_zero, ← e, add_eq_left.1 (congrFun this ⟨0, tendsto_inv_pow_at_top_zero⟩), Derivation.zero_apply]
end ValuationAbsoluteValue
open ValuationAbsoluteValue
theorem field_integer_bound_of_uniform_hypersurfaces : UniformHypersurfaceHypotheses → absolute_value_extension_property_1 := by
  rintro o k E _ _ _ _ n z D₀ μ X f₀ - r η c ε Ω y D tendsto_inv_pow_at_top_zero affine_lie_morphism_of_torsion_fixed h_mem_2487 f ⟨m, m0, l, b, γ, hγ, W⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have ch (i a) := value_direct_sum_ge_log_card o.exists_homogeneous_of_bounded_polynomial tendsto_inv_pow_at_top_zero f (η i) (fun a h => h_mem_2487 a h i) a
  have h_ne_zero_33 : eval_complexity_bound η y ≠ 0 := fun h => by
    obtain ⟨w, wei_121, e⟩ := exists_vecMul_eq_zero_iff.2 h
    refine wei_121 (funext (Fintype.linearIndependent_iff.1 affine_lie_morphism_of_torsion_fixed.ind w (Derivation.ext fun a => ?_)))
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, w j • η j), map_sum, Finset.sum_apply]
    change ∑ i, w i * η i a = 0
    simp only [ch _ a, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, show ∑ i, w i * η i (y j) = 0 from congrFun e j, zero_mul]
  let e := algebraMap E (AlgebraicClosure E)
  have key (p) (u : Fin r → E) (t : Fin r → ℝ) (t0 : ∀ j, 0 ≤ t j) (h : ∀ i j, X.A.v p (X.ξ p i (e (u j))) ≤ t j) :
      X.A.v p (c p).det * X.A.v p (e (eval_complexity_bound η y)) * X.A.v p (e (eval_complexity_bound D u)) ≤ ∏ j, t j := by
    choose κ hκ h_loc_24655 using affine_lie_morphism_of_torsion_fixed.lattice p
    have q : (of fun i j => η i (u j)) = (of fun i j => η i (y j)) * of fun i j => D i (u j) := Matrix.ext fun i j => ch i (u j)
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, eval_complexity_bound, eval_complexity_bound, ← det_mul, ← q, RingHom.map_det, ← det_mul]
    refine nonarchimedean_det_le_prod (X.A.nonarchimedean_sum_le_one_mul p) fun i j => le_of_eq_of_le (congrArg _ (h_loc_24655 i (u j)).symm) (valuation_sum_le_bound (X.A.nonarchimedean_sum_le_one_mul p) (t0 j) fun s _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left ((X.A.v p).nonneg _) (hκ i s).2).trans (h s j)
  have mem (p a) : X.A.v p (e a) ≤ 1 ↔ a ∈ X.O p := by
    have := (X.germ p).val a 1
    rwa [map_one, map_one, map_one, ValuationSubring.valuation_le_one_iff] at this
  have valuation_specialization_of_integral_generator (p i a) (h : a ∈ X.O p) : X.A.v p (X.ξ p i (e a)) ≤ 1 := ((X.germ p).keep i _ ((X.germ p).sub a)).2 ((mem p a).2 h)
  have pos (p) : 0 < X.A.v p (c p).det * X.A.v p (e (eval_complexity_bound η y)) := mul_pos ((X.A.v p).pos (affine_lie_morphism_of_torsion_fixed.matrix_condition_2.1 p)) ((X.A.v p).pos ((map_ne_zero e).2 h_ne_zero_33))
  have norm_sq_mul_pow_le_sum_of_squares (p M g w) (u : Fin r → E) (t : ℝ) (h : (X.O p).valuation g ≤ (X.O p).valuation w * (X.O p).valuation (eval_complexity_bound D u) ^ M)
      (q : X.A.v p (c p).det * X.A.v p (e (eval_complexity_bound η y)) * X.A.v p (e (eval_complexity_bound D u)) ≤ t) : X.A.v p (e g) * (X.A.v p (c p).det * X.A.v p (e (eval_complexity_bound η y))) ^ M ≤ X.A.v p (e w) * t ^ M := by
    rw [← map_pow, ← map_mul, ← (X.germ p).val, map_mul, map_mul, map_pow, map_pow] at h
    refine (mul_le_mul_of_nonneg_right h (pow_pos (pos p) M).le).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (X.A.v p (e (eval_complexity_bound D u)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pos p).le ((X.A.v p).nonneg _)) q M) ((X.A.v p).nonneg _)
  have shifted_commutator_sandwich_eq_zero (p) (u : Fin r → E) (h : ∀ j, u j ∈ X.O p) := (key p u (fun _ => 1) (fun _ => zero_le_one) fun i j => valuation_specialization_of_integral_generator p i _ (h j)).trans_eq Finset.prod_const_one
  have loc (M G) (g : ConvexEquivariantParametrization D μ M (fun _ => 1) G) (g' : ∀ O (n : ℕ) (u : Fin n → E) i, is_valuation_minimal k O u i → ¬ ValuedFieldExtensions_6.Over Ω O → EtaleSolution D O M G (O.valuation (γ O))) (p) :
      X.A.v p (e G) * (X.A.v p (c p).det * X.A.v p (e (eval_complexity_bound η y))) ^ M ≤ max 1 (X.A.v p (e (γ (X.O p)))) := by
    obtain ⟨u, i, D', s, exists_monic_division_degree_bound, un, f', hξ, s1, s2⟩ := (X.germ p).frame
    by_cases exists_invariant_of_bounded_degree : ValuedFieldExtensions_6.Over Ω (X.O p)
    swap
    · obtain ⟨u', h, q⟩ := g' _ _ u i exists_monic_division_degree_bound exists_invariant_of_bounded_degree
      simpa using le_max_of_le_right (b := 1) (norm_sq_mul_pow_le_sum_of_squares p M G _ u' 1 q (shifted_commutator_sandwich_eq_zero p u' h))
    have bounded_complexity_of_uniform_implication : DualDerivationBasis Ω (X.O p) := ⟨(o.dvd_of_frequently_pow_dvd k E f₀.fg _ _ u i exists_monic_division_degree_bound).1.1, exists_invariant_of_bounded_degree⟩
    have h_loc_21154 : 0 < X.A.v p (e (u i)) := (X.A.v p).pos ((map_ne_zero e).2 un.1)
    have h_loc_14093 : X.A.v p (e (u i)) < 1 := not_le.1 fun h => un.2.1.not_ge (by simpa using ((X.germ p).val 1 (u i)).1 (by simpa using h))
    obtain h | ⟨u', i', automorphic_relation_bound, exists_period_isogeny_data⟩ := o.dvd_of_locally_bounded_ratio Ω E f.fg _ y D f _ bounded_complexity_of_uniform_implication
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos p) h_loc_14093
      obtain ⟨u', h, q⟩ := h (u i ^ N)⁻¹
      have := norm_sq_mul_pow_le_sum_of_squares p 1 (u i ^ N)⁻¹ 1 u' 1 (by rwa [map_one]) (shifted_commutator_sandwich_eq_zero p u' h)
      simp only [map_inv₀, map_pow, pow_one, map_one, mul_one, inv_mul_le_one₀ (pow_pos h_loc_21154 N)] at this
      exact (hN.not_ge this).elim
    have πs : X.A.v p (e (u i)) ≤ X.A.v p s := (pow_le_pow_iff_left₀ h_loc_21154.le ((X.A.v p).nonneg s) (Nat.pos_iff_ne_zero.1 (le_max_right (μ (X.O p)) 1))).1
      ((pow_le_pow_of_le_one h_loc_21154.le h_loc_14093.le (Nat.sub_le _ _)).trans s2.ge)
    have := norm_sq_mul_pow_le_sum_of_squares p M (G * u i ^ (M - M ⌈/⌉ μ (X.O p))) 1 u' (X.A.v p s) (by rw [map_one]; exact ((o.finite_bound_of_analytic_condition Ω E f.fg _ y D f _ bounded_complexity_of_uniform_implication).2.1 u' i' _ _ _ automorphic_relation_bound exists_period_isogeny_data).1 (g _ bounded_complexity_of_uniform_implication _ un))
      ((key p u' (fun j => if j = i' then X.A.v p s else 1) (fun j => by split_ifs; exacts [(X.A.v p).nonneg s, zero_le_one]) fun a j => ?_).trans_eq (by simp))
    · rw [map_one, map_one, one_mul, map_mul, map_mul, map_pow, map_pow, mul_right_comm] at this
      exact le_max_of_le_left ((mul_le_iff_le_one_left (pow_pos h_loc_21154 _)).1 (this.trans (s1 M)))
    split_ifs with h
    swap
    · exact valuation_specialization_of_integral_generator p a _ ((o.dvd_of_frequently_pow_dvd Ω E f.fg _ _ u' i' automorphic_relation_bound).2.1 j)
    have w : u' i' / u i ∈ X.O p := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (un.2.2 _ exists_period_isogeny_data.2.1) zero_le
    rw [h, ← div_mul_cancel₀ (u' i') un.1, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine ((X.A.nonarchimedean_sum_le_one_mul p) _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · refine (mul_le_of_le_one_left ((X.A.v p).nonneg _) ((mem p _).2 w)).trans ?_
      rw [hξ, f'.dual]
      split_ifs <;> simp
    exact (mul_le_of_le_one_right h_loc_21154.le (valuation_specialization_of_integral_generator p a _ w)).trans πs
  have sl := affine_lie_morphism_of_torsion_fixed.slope r 1 (by rw [transpose_one]; exact linearIndependent_rows_of_det_ne_zero (by simp)) (by simp)
  simp only [finrank_adjoin_le_card_of_galois_labels, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, witt_matrix_residue_comparison] at sl
  have h_lt_398 : 0 < ε * r := mul_pos affine_lie_morphism_of_torsion_fixed.pos (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero)
  obtain ⟨s, hs⟩ := exists_nat_gt ((∑ᶠ p, Real.log (max 1 (X.A.v p (e (γ (X.O p)))))) / (ε * r))
  obtain ⟨G, period_function_space, g, g'⟩ := W s
  have x0 := mul_ne_zero period_function_space (pow_ne_zero (m * (s + 1)) h_ne_zero_33)
  have pr := X.A.prod _ x0
  have fn := (((X.A.fin (G * eval_complexity_bound η y ^ (m * (s + 1)))).union (X.A.fin (G * eval_complexity_bound η y ^ (m * (s + 1)))⁻¹)).union affine_lie_morphism_of_torsion_fixed.matrix_condition_2.2).union (finite_iUnion fun i => X.A.fin (b i))
  simp only [X.emb] at pr fn
  rw [finsum_eq_sum_of_support_subset _ (s := fn.toFinset) fun p h => ?_] at pr sl hs
  · have := Finset.sum_le_sum fun p (_ : p ∈ fn.toFinset) => show Real.log (X.A.v p (e (G * eval_complexity_bound η y ^ (m * (s + 1))))) + (m * (s + 1) : ℕ) * Real.log (X.A.v p (c p).det) ≤ _ from
      le_of_eq_of_le (by
        rw [← Real.log_pow, ← Real.log_mul ((X.A.v p).ne_zero ((map_ne_zero e).2 x0)) (pow_ne_zero _ ((X.A.v p).ne_zero (affine_lie_morphism_of_torsion_fixed.matrix_condition_2.1 p))), map_mul, map_mul, map_pow, map_pow, mul_pow]
        ring_nf) (Real.log_le_log (mul_pos ((X.A.v p).pos ((map_ne_zero e).2 period_function_space)) (pow_pos (pos p) _)) (loc _ G g g' p))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, pr] at this
    rw [div_lt_iff₀ h_lt_398] at hs
    have : (s : ℝ) ≤ (m * (s + 1) : ℕ) := Nat.cast_le.2 ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ m0))
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  all_goals refine fn.coe_toFinset.ge (by_contra fun q => h ?_)
  all_goals simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_not, map_inv₀] at q
  all_goals beta_reduce
  all_goals first
    | rw [(hγ _).2 fun i => (mem p _).1 (q.2 i), map_one, map_one, max_self, Real.log_one]
    | rw [q.1.2.2, Real.log_one]
    | rw [le_antisymm q.1.1.1 ((inv_le_one₀ ((X.A.v p).pos ((map_ne_zero _).2 x0))).1 q.1.1.2), Real.log_one]
end ProjectiveVarieties_1.K
