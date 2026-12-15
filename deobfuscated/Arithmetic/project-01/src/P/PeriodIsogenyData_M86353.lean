import P.SquareCornerBounds_M87876

set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace.UltraproductTransport
open E291425 ValuedFieldExtensions_6 UniformBounds_1 Set Filter
section points
variable {R E ι : Type} [Field R] [Field E] {G G' : Finset R} {p : R → E}
theorem mono (h : WittCoordinateLift ℤ G p) (s : G' ⊆ G) : WittCoordinateLift ℤ G' p := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.2 s))), fun a => ?_⟩
  rw [AlgHom.comp_apply, e, Subalgebra.coe_inclusion]
def PeriodIsogenyData (G : Finset R) : Submonoid R where
  carrier := {g | g ∈ Algebra.adjoin ℤ (G : Set R) ∧ g⁻¹ ∈ Algebra.adjoin ℤ (G : Set R)}
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [mul_inv]; exact mul_mem h.2 h'.2⟩
  one_mem' := ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩
theorem hom (h : WittCoordinateLift ℤ G p) : p 0 = 0 ∧ p 1 = 1 ∧ (∀ a ∈ PeriodIsogenyData G, ∀ b ∈ PeriodIsogenyData G, p (a * b) = p a * p b) ∧ (∀ a ∈ PeriodIsogenyData G, ∀ n : ℕ, p (a ^ n) = p a ^ n) ∧ ∀ a ∈ PeriodIsogenyData G, a ≠ 0 → p a ≠ 0 := by
  obtain ⟨φ, e⟩ := h
  have m : ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ b ∈ Algebra.adjoin ℤ (G : Set R), p (a * b) = p a * p b := fun a ha b hb =>
    (e (⟨a, ha⟩ * ⟨b, hb⟩)).symm.trans ((map_mul φ _ _).trans (congrArg₂ (· * ·) (e _) (e _)))
  have o : p 1 = 1 := (e 1).symm.trans (map_one φ)
  exact ⟨(e 0).symm.trans (map_zero φ), o, fun a ha b hb => m a ha.1 b hb.1, fun a ha n => (e (⟨a, ha.1⟩ ^ n)).symm.trans ((map_pow φ _ _).trans (congrArg (· ^ n) (e _))),
    fun a ha n => left_ne_zero_of_mul_eq_one (b := p a⁻¹) (by rw [← m a ha.1 _ ha.2, mul_inv_cancel₀ n, o])⟩
theorem integral_unfold_periodization {Z : Set R} (h : Z.Finite) (G₀ : Finset R) : ∃ G, G₀ ⊆ G ∧ ∀ a ∈ Z, a ∈ PeriodIsogenyData G := by
  classical
  exact ⟨G₀ ∪ (h.toFinset ∪ h.toFinset.image (·⁻¹)), Finset.subset_union_left, fun a m => ⟨Algebra.subset_adjoin (by simp [m]), Algebra.subset_adjoin (by simp [m])⟩⟩
theorem power_series_map_of_derivations (valuation_comap_is_equiv : exists_valuation_preserving_comparisons) (h : WittCoordinateLift ℤ G p) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) : ∃ O : ValuationSubring R,
    ∀ a ∈ PeriodIsogenyData G, ∀ b ∈ PeriodIsogenyData G, O.valuation a ≤ O.valuation b ↔ w (p a) ≤ w (p b) := by
  obtain ⟨O, e⟩ := valuation_comap_is_equiv R E G p w.valuationSubring h
  obtain ⟨z, -, -, -, n⟩ := hom h
  refine ⟨O, fun a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | exi_122
  · rw [z, map_zero, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero]
    exact ⟨fun u => u ▸ z, fun u => by_contra fun v => n a ha v u⟩
  · exact (e a ha.1 b hb.1 (n b hb exi_122)).trans (w.isEquiv_valuation_valuationSubring _ _).symm
theorem comparison_of_fixed_algebraics {Z : Set R} (h : Z.Finite) : ∃ Y : Finset R, ∀ O O' : ValuationSubring R, (∀ y ∈ Y, y ∈ O ↔ y ∈ O') →
    ∀ a ∈ Z, ∀ b ∈ Z, O.valuation a ≤ O.valuation b ↔ O'.valuation a ≤ O'.valuation b := by
  refine ⟨(h.image2 (· / ·) h).toFinset, fun O O' e a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | exi_122
  · simp
  have r : ∀ O : ValuationSubring R, O.valuation a ≤ O.valuation b ↔ a / b ∈ O := fun O => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 exi_122))]
  rw [r, r, e _ ((Finite.mem_toFinset _).2 (mem_image2_of_mem ha hb))]
theorem etale_solution_iff [Fintype ι] [Nonempty ι] (O : ValuationSubring R) (y : ι → R) : ∃ i, sup_coordinate_valuation O y = O.valuation (y i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2
theorem exists_ring_model_of_galois_rat_func (exists_finite_valuation_cover_2 : ultrafilter_weight_splitting_principle) {Ω B σ κ : Type} [Field Ω] [CharZero Ω] [Algebra Ω R] [Finite ι] [Finite σ] [Fintype κ] (J : Set ι) (x : ι → R) (u : B → σ → R) (F : R) (W : B → κ → R)
    (h : ∀ O, Over Ω O → ∃ β, (uniform_polynomial_criterion J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧ ∃ l, O.valuation F ≤ O.valuation (W β l)) : ∃ (U : Finset B) (T : Finset Ω),
      ∀ O : ValuationSubring R, ∃ β ∈ U, ((∀ c ∈ T, algebraMap Ω R c ∈ O) → uniform_polynomial_criterion J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧
        ∃ c, (c = 1 ∨ c ∈ T) ∧ ∃ l, O.valuation F ≤ O.valuation (algebraMap Ω R c * W β l) := by
  classical
  obtain ⟨U, T, a⟩ := (exists_finite_valuation_cover_2 Ω R).1 B _ (fun β => (comparison_of_fixed_algebraics ((((finite_range x).union (finite_range (u β))).union (finite_range (W β))).insert F |>.insert 1)).imp fun Y e O O' y q =>
    ⟨fun o j => by
      have := q.1 (o.imp fun i w => ⟨w.1, fun l => (e O O' y _ (by simp) _ (by simp)).2 (w.2 l)⟩) j
      rw [← map_one O.valuation] at this
      rw [← map_one O'.valuation]
      exact le_antisymm ((e O O' y _ (by simp) _ (by simp)).1 this.le) ((e O O' y _ (by simp) _ (by simp)).1 this.ge),
    q.2.imp fun l w => (e O O' y _ (by simp) _ (by simp)).1 w⟩) h
  obtain ⟨T', b⟩ := (exists_finite_valuation_cover_2 Ω R).2 (U × κ) (fun q => W q.1 q.2) F fun O o => by
    obtain ⟨β, m, -, l, w⟩ := a O fun c _ => o c
    exact w.trans (Finset.le_sup (f := fun q : U × κ => O.valuation (W q.1 q.2)) (Finset.mem_univ (⟨β, m⟩, l)))
  obtain ⟨β₀, m₀, -, l₀, -⟩ := a ⊤ fun _ _ => ValuationSubring.mem_top _
  have : Nonempty (U × κ) := ⟨⟨β₀, m₀⟩, l₀⟩
  refine ⟨U, T ∪ T', fun O => ?_⟩
  by_cases o : ∀ c ∈ T, algebraMap Ω R c ∈ O
  · obtain ⟨β, m, q, l, w⟩ := a O o
    exact ⟨β, m, fun _ => q, 1, .inl rfl, l, by rwa [map_one, one_mul]⟩
  obtain ⟨q, e⟩ := etale_solution_iff O fun q : U × κ => W q.1 q.2
  obtain ⟨c, c1, c2⟩ : ∃ c, (c = 1 ∨ c ∈ T ∪ T') ∧ UniformBounds_1.ht (fun c : T' => algebraMap Ω R c) O ≤ O.valuation (algebraMap Ω R c) := by
    rcases le_total (sup_coordinate_valuation O fun c : T' => algebraMap Ω R c) 1 with w | w
    · exact ⟨1, .inl rfl, by rw [map_one, map_one]; exact max_le le_rfl w⟩
    obtain ⟨c, -⟩ := (Finset.le_sup_iff (zero_lt_one' O.ValueGroup)).1 w
    have : Nonempty T' := ⟨c⟩
    obtain ⟨c, e⟩ := etale_solution_iff O fun c : T' => algebraMap Ω R c
    exact ⟨c, .inr (Finset.mem_union_right _ c.2), max_le (w.trans e.le) e.le⟩
  exact ⟨q.1, q.1.2, fun w => (o fun c m => w c (Finset.mem_union_left _ m)).elim, c, c1, q.2, (b O).trans (by rw [map_mul, e]; exact mul_le_mul_left c2 _)⟩
end points
section exists_bounded_integral_vectors
variable {k E B σ ι α β τ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [IsCurveFunctionField k E] [Fintype ι] [Fintype α] [Fintype β]
theorem eval_eq_sum_of_degree_cover {f : τ → ℤ} (h : (Function.support f).Finite) : ∀ᶠ S : Finset τ in atTop, ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  (eventually_ge_atTop h.toFinset).mono fun _ hS => finsum_eq_sum_of_support_subset f fun _ wed_100 => hS (h.mem_toFinset.2 wed_100)
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k E] in
theorem valuation_bound_of_scaled_power (v : Place_1 k E) {F x₀ c j : E} {a : α → E} {x : ι → E} {l : α} {i : ι} {A m : ℕ} (fixed_subfield : F ≠ 0) (x0 : x₀ ≠ 0) (exists_preimage_of_mem_degree_zero : 0 < A)
    (h : v.val (F ^ A * x₀) ≤ v.val (c * ((a l * j ^ m) ^ A * x i))) : v.valuation_pow_degree_le_of_total_degree_le c + (A * (v.valuation_pair_one_supported a + m * v.valuation_pow_degree_le_of_total_degree_le j) + v.valuation_pair_one_supported x) ≤ A * v.valuation_pow_degree_le_of_total_degree_le F + v.valuation_pow_degree_le_of_total_degree_le x₀ := by
  have n := mul_ne_zero (pow_ne_zero A fixed_subfield) x0
  have n' : c * ((a l * j ^ m) ^ A * x i) ≠ 0 := fun z => n (by rwa [z, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := mul_ne_zero_iff.1 n'
  obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := mul_ne_zero_iff.1 power_growth_estimate_of_le_pow
  obtain ⟨mixed_sum_le_cube, triple_mul_le_cube⟩ := mul_ne_zero_iff.1 (ne_zero_pow exists_preimage_of_mem_degree_zero.ne' polynomial_bound_by_sixth_power)
  rw [v.transfer_of_surjective_reindexing n, v.transfer_of_surjective_reindexing n', WithZero.exp_le_exp, neg_le_neg_iff, v.valuation_exponent_mul n1 power_growth_estimate_of_le_pow, v.valuation_exponent_mul polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube, v.valuation_exponent_mul (pow_ne_zero A fixed_subfield) x0, v.valuation_exponent_pow, v.valuation_exponent_pow, v.valuation_exponent_mul mixed_sum_le_cube triple_mul_le_cube, v.valuation_exponent_pow] at h
  have a1 := mul_le_mul_of_nonneg_left ((v.domain_condition_iff_valuation_le mixed_sum_le_cube).1 (v.domain_vector_at_coordinate a l)) (Int.natCast_nonneg A)
  have a2 := (v.domain_condition_iff_valuation_le eight_mul_sq_le_add_three_cube).1 (v.domain_vector_at_coordinate x i)
  linarith
theorem matrix_specialization_of_nonzero_coord [Finite B] [Finite σ] {J : Set ι} {x : ι → E} {j₀ : ι} (hj : j₀ ∈ J) (x0 : x j₀ ≠ 0) (f : β → E) (a : α → E) (j : B → E) (u : B → σ → E) (T : Finset τ) (c : τ → E)
    (A m : ℕ) (b : Place_1 k E → B) (h : ∀ v : Place_1 k E, ((∀ t ∈ T, 0 ≤ v.valuation_pow_degree_le_of_total_degree_le (c t)) → uniform_polynomial_criterion J v.val x → ∀ i, v.valuation_pow_degree_le_of_total_degree_le (u (b v) i) = 0) ∧
      A * (v.valuation_pair_one_supported a + m * v.valuation_pow_degree_le_of_total_degree_le (j (b v))) + v.valuation_pair_one_supported x ≤ A * v.valuation_pair_one_supported f + v.valuation_pow_degree_le_of_total_degree_le (x j₀) + ∑ t ∈ T, max (-v.valuation_pow_degree_le_of_total_degree_le (c t)) 0) :
    A * E291425.ht k f ≤ A * E291425.ht k a + A * m * ∑ᶠ v, exists_column_choice_for_det_product (j (b v)) (u (b v)) v + E291425.ht k x + (A * m + 1) * ∑ t ∈ T, (finrank_adjoin_le_card_of_galois_labels k (c t) : ℤ) + A * m * count_1 k J x := by
  classical
  have f1 : (Function.support fun v => exists_column_choice_for_det_product (j (b v)) (u (b v)) v).Finite :=
    (finite_iUnion fun β => (finite_support_place_exponents (k := k) (j β)).union (finite_iUnion fun i => finite_support_place_exponents (k := k) (u β i))).subset fun v m => mem_iUnion.2 ⟨b v, by
      by_contra n
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_not] at n
      exact m (by simp only [exists_column_choice_for_det_product, n.1, n.2, ↓reduceIte, neg_zero, sub_zero])⟩
  have f2 : {v : Place_1 k E | ¬ uniform_polynomial_criterion J v.val x}.Finite := Finite.subset (finite_support_valuation_difference (k := k) x (x j₀)) fun v m z =>
    m ⟨j₀, hj, fun i => by rw [v.transfer_of_surjective_reindexing x0, sub_eq_zero.1 z]; exact v.domain_vector_at_coordinate x i⟩
  obtain ⟨S, ⟨s1, s2⟩, ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩, det_102⟩ := (((eval_eq_sum_of_degree_cover (finite_support_valuation_difference (k := k) f 1)).and (eval_eq_sum_of_degree_cover (finite_support_valuation_difference (k := k) a 1))).and (((eval_eq_sum_of_degree_cover f1).and (eval_eq_sum_of_degree_cover (finite_support_valuation_difference (k := k) x (x j₀)))).and
    ((eventually_all_finset T).2 fun t _ => eval_eq_sum_of_degree_cover (finite_support_negative_valuation_part (k := k) (c t))))).exists
  have e : ∑ t ∈ T, (finrank_adjoin_le_card_of_galois_labels k (c t) : ℤ) = ∑ v ∈ S, ∑ t ∈ T, max (-v.valuation_pow_degree_le_of_total_degree_le (c t)) 0 := (Finset.sum_congr rfl fun t m => (pole_degree_formula (c t)).symm.trans (det_102 t m)).trans Finset.sum_comm
  have q : (∑ v ∈ S, if ¬ uniform_polynomial_criterion J v.val x then 1 else 0 : ℤ) ≤ count_1 k J x := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    exact Int.ofNat_le.2 (ncard_le_ncard (fun v m => (Finset.mem_filter.1 m).2) f2)
  have p : (0 : ℤ) ≤ A * m := by positivity
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left q p) _)
  rw [height_eq_sum_place_differences f 1, height_eq_sum_place_differences a 1, height_eq_sum_place_differences x (x j₀), s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, e]
  simp only [Finset.mul_sum S, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have symmetric_shear_conjugation : ∀ t ∈ T, 0 ≤ max (-v.valuation_pow_degree_le_of_total_degree_le (c t)) 0 := fun _ _ => le_max_right _ _
  have g : -v.valuation_pow_degree_le_of_total_degree_le (j (b v)) ≤ exists_column_choice_for_det_product (j (b v)) (u (b v)) v + ∑ t ∈ T, max (-v.valuation_pow_degree_le_of_total_degree_le (c t)) 0 + if ¬ uniform_polynomial_criterion J v.val x then 1 else 0 := by
    have := Finset.sum_nonneg symmetric_shear_conjugation
    unfold exists_column_choice_for_det_product
    split_ifs with y y' <;> try omega
    obtain ⟨t, m, w⟩ : ∃ t ∈ T, v.valuation_pow_degree_le_of_total_degree_le (c t) < 0 := by
      by_contra! n
      exact y.elim fun i z => z ((h v).1 n (by tauto) i)
    have := Finset.single_le_sum symmetric_shear_conjugation m
    omega
  have := mul_le_mul_of_nonneg_left g p
  have := (h v).2
  rw [v.neighborhood_condition_prod]
  linarith
end exists_bounded_integral_vectors
theorem fin {A m C C' g h h' n : ℕ} {f a x l : ℤ} {ε z : ℝ} (exists_preimage_of_mem_degree_zero : 0 < A) (m0 : 0 < m) (e : 1 ≤ ε * A) (x0 : 0 ≤ x) (hh : h' ≤ h) (c : m * C + m + 1 ≤ C')
    (h1 : A * f ≤ A * a + A * m * l + x + (A * m + 1) * (h : ℤ) + A * m * n) (h2 : (l : ℝ) ≤ ε / m * z + C * (g + h')) : (f : ℝ) ≤ m * n + a + ε * (x + z) + C' * (g + h) := by
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast exists_preimage_of_mem_degree_zero
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have h1 : (A * f : ℝ) ≤ A * a + A * m * l + x + (A * m + 1) * h + A * m * n := by exact_mod_cast h1
  have hh : (h' : ℝ) ≤ h := by exact_mod_cast hh
  have c : (m * C + m + 1 : ℝ) ≤ C' := by exact_mod_cast c
  have h3 : (m * l : ℝ) ≤ ε * z + m * C * (g + h) := by
    have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hh _) C.cast_nonneg) _)) m1.le
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ m1.ne', ← mul_assoc] at this
  have h4 := mul_le_mul_of_nonneg_right e (Int.cast_nonneg (R := ℝ) x0)
  have h5 := mul_le_mul_of_nonneg_right A1 h.cast_nonneg
  have abv_100 := mul_le_mul_of_nonneg_left h3 A.cast_nonneg
  have h7 := mul_le_mul_of_nonneg_right c (add_nonneg g.cast_nonneg h.cast_nonneg)
  have h_loc_9582 : (0 : ℝ) ≤ (m + 1) * g := by positivity
  have h_loc_102 : (f : ℝ) ≤ a + (ε * z + m * C * (g + h)) + ε * x + (m + 1) * h + m * n := le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le A1)
  linarith

theorem root_coordinate_bound_of_finite (h_arg_4476 : root_coordinate_subspace.number_field_place_condition_23) (exists_finite_valuation_cover_2 : root_coordinate_subspace.ultrafilter_weight_splitting_principle) (valuation_comap_is_equiv : root_coordinate_subspace.exists_valuation_preserving_comparisons) (h_arg_11607 : root_coordinate_subspace.absolute_value_bound_condition_23) : root_coordinate_subspace.log_family_specialization_height_bound := by
  classical
  intro Ω R _ _ _ _ n z D co ι α _ _ J x j₀ hj x0 m m0 a a0 s f hf ε e0
  obtain ⟨A, hA⟩ := exists_nat_gt ε⁻¹
  have exists_preimage_of_mem_degree_zero : 0 < A := Nat.cast_pos.1 ((inv_pos.2 e0).trans hA)
  have : Nonempty α := (Function.ne_iff.1 a0).nonempty
  have : Nonempty ι := ⟨j₀⟩
  choose U T hU using fun i => exists_ring_model_of_galois_rat_func (Ω := Ω) exists_finite_valuation_cover_2 J x (fun β : {u : Fin n → R // eval_coordinate_pair D u ≠ 0} => β.1) (f i ^ A * x j₀)
    (fun β (q : α × ι) => (a q.1 * eval_coordinate_pair D β.1 ^ m) ^ A * x q.2) fun O o => by
      obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ := h_arg_4476 Ω R n z D co ι α J x j₀ hj x0 m m0 a a0 (f i) (hf i) A exists_preimage_of_mem_degree_zero O o
      obtain ⟨l, e⟩ := etale_solution_iff O a
      obtain ⟨l', e'⟩ := etale_solution_iff O x
      exact ⟨⟨u, u0⟩, u1, (l, l'), mem_subfield_of_algebraic_sequence.trans_eq (by simp only [e, e', map_mul, map_pow])⟩
  obtain ⟨G₀, T₀, C, H⟩ := h_arg_11607 Ω R n z D co (Σ i, U i) (fun β => β.2.1.1) (fun β => β.2.1.2) (ε / m) (by positivity)
  obtain ⟨T', t0, t1⟩ : ∃ T' : Finset Ω, T₀ ⊆ T' ∧ ∀ i, T i ⊆ T' :=
    ⟨T₀ ∪ Finset.univ.biUnion T, Finset.subset_union_left, fun i => (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)).trans Finset.subset_union_right⟩
  obtain ⟨G, symmetric_shear_conjugation, g1⟩ := integral_unfold_periodization (((finite_range x).union ((finite_range a).union (finite_range f))).union ((T'.finite_toSet.image (algebraMap Ω R)).union
    ((finite_range fun β : Σ i, U i => eval_coordinate_pair D β.2.1.1).union (finite_range fun q : (Σ i, U i) × Fin n => q.1.2.1.1 q.2)))) G₀
  have exists_uniform_factorial_threshold : ∀ i, x i ∈ PeriodIsogenyData G := fun i => g1 _ (.inl (.inl ⟨i, rfl⟩))
  have ga : ∀ i, a i ∈ PeriodIsogenyData G := fun i => g1 _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have invariant_eq_prod_one_sub_sq : ∀ i, f i ∈ PeriodIsogenyData G := fun i => g1 _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have gc : ∀ c ∈ T', algebraMap Ω R c ∈ PeriodIsogenyData G := fun c m => g1 _ (.inr (.inl ⟨c, m, rfl⟩))
  have gj : ∀ i, ∀ β ∈ U i, eval_coordinate_pair D β.1 ∈ PeriodIsogenyData G := fun i β m => g1 _ (.inr (.inr (.inl ⟨⟨i, β, m⟩, rfl⟩)))
  have is_unit_det_of_mem_group : ∀ i, ∀ β ∈ U i, ∀ j, β.1 j ∈ PeriodIsogenyData G := fun i β m j => g1 _ (.inr (.inr (.inr ⟨(⟨i, β, m⟩, j), rfl⟩)))
  refine ⟨G, T', m * C + m + 1, fun k E _ _ _ _ _ _ p hp => ?_⟩
  obtain ⟨-, p1, pm, pp, exists_factorial_unit_bound⟩ := hom hp
  have n1 := ht_nonneg_of_number_field (k := k) (p ∘ x)
  rcases eq_or_ne (p ∘ f) 0 with pair_eq_code_of_equality | pair_eq_code_of_equality
  · have n1 : (0 : ℝ) ≤ E291425.ht k (p ∘ x) := Int.cast_nonneg n1
    have power_growth_estimate_of_le_pow : (0 : ℝ) ≤ E291425.ht k (p ∘ a) := Int.cast_nonneg (ht_nonneg_of_number_field _)
    simp only [pair_eq_code_of_equality, E291425.ht, valuation_pair_zero, neg_zero, finsum_zero, Int.cast_zero] at n1 power_growth_estimate_of_le_pow ⊢
    positivity
  have : ∀ v : Place_1 k E, ∃ β : Σ i, U i, ((∀ t ∈ T', 0 ≤ v.valuation_pow_degree_le_of_total_degree_le (p (algebraMap Ω R t))) → uniform_polynomial_criterion J v.val (p ∘ x) → ∀ i, v.valuation_pow_degree_le_of_total_degree_le (p (β.2.1.1 i)) = 0) ∧
      A * (v.valuation_pair_one_supported (p ∘ a) + m * v.valuation_pow_degree_le_of_total_degree_le (p (eval_coordinate_pair D β.2.1.1))) + v.valuation_pair_one_supported (p ∘ x) ≤ A * v.valuation_pair_one_supported (p ∘ f) + v.valuation_pow_degree_le_of_total_degree_le (p (x j₀)) + ∑ t ∈ T', max (-v.valuation_pow_degree_le_of_total_degree_le (p (algebraMap Ω R t))) 0 := fun v => by
    obtain ⟨i, i0, ist_101⟩ := v.exists_coordinate_attaining_valuation_1 pair_eq_code_of_equality
    obtain ⟨O, e⟩ := power_series_map_of_derivations valuation_comap_is_equiv hp v.val
    obtain ⟨β, exi_122, evr_100, c, c1, q, w⟩ := hU i O
    refine ⟨⟨i, β, exi_122⟩, fun y o j => ?_, ?_⟩
    · have := evr_100 (fun c m => by
        rw [← O.valuation_le_one_iff, ← map_one O.valuation, e _ (gc c (t1 i m)) _ (one_mem _), p1, map_one]
        exact v.domain_zero_iff_valuation_le_one.1 (v.order_condition_iff_div_uniformizer.2 (.inr (y c (t1 i m))))) (o.imp fun l w => ⟨w.1, fun l' => (e _ (exists_uniform_factorial_threshold l') _ (exists_uniform_factorial_threshold l)).2 (w.2 l')⟩) j
      rw [← map_one O.valuation] at this
      have := le_antisymm ((e _ (is_unit_det_of_mem_group i β exi_122 j) _ (one_mem _)).1 this.le) ((e _ (one_mem _) _ (is_unit_det_of_mem_group i β exi_122 j)).1 this.ge)
      rw [Place_1.valuation_pow_degree_le_of_total_degree_le, this, p1, map_one, WithZero.log_one, neg_zero]
    have c2 : algebraMap Ω R c ∈ PeriodIsogenyData G := c1.elim (fun u => by rw [u, map_one]; exact one_mem _) fun u => gc c (t1 i u)
    have curve_point_vanishing_of_fiber_hypotheses : -v.valuation_pow_degree_le_of_total_degree_le (p (algebraMap Ω R c)) ≤ ∑ t ∈ T', max (-v.valuation_pow_degree_le_of_total_degree_le (p (algebraMap Ω R t))) 0 := c1.elim
      (fun u => by rw [u, map_one, p1, v.neighborhood_condition_prod]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _) fun u => (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun t => max (-v.valuation_pow_degree_le_of_total_degree_le (p (algebraMap Ω R t))) 0) (fun _ _ => le_max_right _ _) (t1 i u))
    have derivation_coordinate_eq_sum := pow_mem (gj i β exi_122) m
    have deriv_eq_sub_base_value := mul_mem (ga q.1) derivation_coordinate_eq_sum
    have tensor_valuation_bound := mul_mem (pow_mem deriv_eq_sub_base_value A) (exists_uniform_factorial_threshold q.2)
    have w := (e _ (mul_mem (pow_mem (invariant_eq_prod_one_sub_sq i) A) (exists_uniform_factorial_threshold j₀)) _ (mul_mem c2 tensor_valuation_bound)).1 w
    rw [pm _ (pow_mem (invariant_eq_prod_one_sub_sq i) A) _ (exists_uniform_factorial_threshold j₀), pp _ (invariant_eq_prod_one_sub_sq i), pm _ c2 _ tensor_valuation_bound, pm _ (pow_mem deriv_eq_sub_base_value A) _ (exists_uniform_factorial_threshold q.2), pp _ deriv_eq_sub_base_value, pm _ (ga q.1) _ derivation_coordinate_eq_sum, pp _ (gj i β exi_122)] at w
    have := valuation_bound_of_scaled_power v (a := p ∘ a) (x := p ∘ x) i0 (exists_factorial_unit_bound _ (exists_uniform_factorial_threshold j₀) x0) exists_preimage_of_mem_degree_zero w
    rw [← ist_101]
    dsimp only at this ⊢
    linarith
  choose b hb using this
  have h1 := matrix_specialization_of_nonzero_coord hj (x := p ∘ x) (exists_factorial_unit_bound _ (exists_uniform_factorial_threshold j₀) x0) (p ∘ f) (p ∘ a) (fun β : Σ i, U i => p (eval_coordinate_pair D β.2.1.1)) (fun β => p ∘ β.2.1.1) T' (fun t => p (algebraMap Ω R t)) A m b hb
  rw [← Nat.cast_sum] at h1
  exact fin exists_preimage_of_mem_degree_zero m0 ((inv_le_iff_one_le_mul₀' e0).1 hA.le) n1 (Finset.sum_le_sum_of_subset t0) le_rfl h1 (H k E p (mono hp symmetric_shear_conjugation) b)
end root_coordinate_subspace.UltraproductTransport
