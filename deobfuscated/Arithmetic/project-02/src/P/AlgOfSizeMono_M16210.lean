module
public import P.DifferentialPointConfiguration_M63776
public import P.AbsoluteValueValuationTransfer_M60172
public import P.EffectiveFormBoundMono_M06258
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open Polynomial w_arith.V.EffectiveForm_1 w_arith.V.bombieri_lang_height_hypothesis

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, he⟩

private theorem taylor_coeff_sum {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def extend_polynomial_hom (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem bounded_extend_polynomial (n j : ℕ) : Bounded_1 (3 * n + 2) (extend_polynomial_hom n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), Bounded_1 (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : Bounded_1 n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      bombieri_lang_height_conjecture_1.bounded_int_const (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add hc (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (some k)))
      (bombieri_lang_height_conjecture_1.bounded_pow_1 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (σ := Option ℕ) none) (k - j))
    exact bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) h1
  have := bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two _ _ h
  exact bombieri_lang_height_conjecture_1.effective_form_bound_mono (by simp; omega) this

private theorem aeval_shift_coeff {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (extend_polynomial_hom p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [taylor_coeff_sum, extend_polynomial_hom, map_sum]
  simp [mul_comm, mul_left_comm]

private theorem invariant_siegel_family_mono_2 {E : FinitelyIndexedField} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.Inv_100 g w) :
    E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_111 h (hw.2.2 l)⟩

private theorem alg_of_size_div {G : ℕ → ℕ} (hG : Num_100 G) (hA : Pol_100.integral_subfield_condition_1 G) {E : FinitelyIndexedField} {g : ℕ} {u v : E.K}
    (hu : Alg_102 g E.y u) (wed_100 : Alg_102 g E.y v) : Alg_102 (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (alg_111 (hG.weight_lt_of_boundary_bound g).le hu) (hA E g v v wed_100 wed_100).2.2.2.1).2.1

private theorem linear_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem integral_and_minpoly_degree {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (exists_weighted_homogeneous_monic_relation : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt exists_weighted_homogeneous_monic_relation

private theorem derivation_size_condition_of_subset_of_le {E : FinitelyIndexedField} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : derivation_size_condition E O strict D L b') : derivation_size_condition E O strict D L b :=
  fun f hf hs => hD f hf (alg_111 h hs)

private theorem valuation_polynomial_bound_9 (simple : is_search_approximation) (exists_uniform_weight_relation : absolute_value_valuation_condition_14) (mab_100 : absolute_valuation_condition_15) {G : ℕ → ℕ}
    (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (scaled_root_bound : alg_size_bound_of_polynomial_root G) (stable_subspace_of_commuting_span : minpoly_degree_and_coeff_size_bounds G) (E : FinitelyIndexedField) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.Inv_100 g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → derivation_size_condition E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, Alg_102 b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → log_derivative_valuation_condition O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, Alg_102 (G^[k] b) E.y f → log_derivative_valuation_condition O strict D f := by
    intro k hk
    refine derivation_size_condition_of_subset_of_le ?_ hD
    rw [← Function.iterate_mul]
    exact hG.iterate_le_size_add_mul (by nlinarith) le_rfl
  have hD' : derivation_size_condition E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have h_le_8493 : g ≤ G^[5] b := hb.trans (hG.le_iterate_of_growth 5 b)
  obtain ⟨h_le_2509, hcoeff⟩ := stable_subspace_of_commuting_span E b γ c x (invariant_siegel_family_mono_2 hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ derivation_valuation_bound_zero O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, Alg_102 (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have h_monic_23 : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have h_monic_17 : F.Monic := (minpoly.monic hxi).map _
  have h_le_5286 : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have h_loc_21052 : x ∈ F.roots :=
    (mem_roots h_monic_17.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_loc_21359⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase h_loc_21052).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, h_loc_21359] at h
    exact (Multiset.nodup_cons.1 h).1
  have hne_107 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_monic_17
    rwa [h_loc_21359, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_le_8549 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine derivation_bound_of_not_mem simple exists_uniform_weight_relation O strict D x R hx0 hxR h_le_8549 fun i j => ?_
    rw [← hne_107]
    exact derivation_bound_of_coeff_ratios O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (h_monic_23 i) (h_monic_23 j)) (alg_of_size_div hG exists_bihomogeneous_coordinates.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at h_le_8549
  obtain ⟨y₁, h_arg_8714, hy₁⟩ := h_le_8549
  obtain ⟨y₀, h_arg_12705, h_arg_996⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_arg_8714⟩
  rw [Multiset.mem_toFinset] at h_arg_12705
  have h_loc_21585 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => h_arg_996 y (Multiset.mem_toFinset.2 hy)
  have h_ne_43 : y₀ ≠ x := fun h => hxR (h ▸ h_arg_12705)
  have hlt : O.valuation (x - y₀) < O.valuation x := (h_loc_21585 y₁ h_arg_8714).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := mab_100 E.K O hO x y₀ R h_arg_12705 h_ne_43 h_loc_21585
  rw [← hne_107] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have has_matrix_derivative_at_ratio : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : Alg_102 (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 has_matrix_derivative_at_ratio
    have hPc : ∀ k, Alg_102 (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact alg_111 (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have h_loc_21313 : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (h_le_5286 ▸ h_le_2509)
      have hm := (exists_bihomogeneous_coordinates.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (exists_bihomogeneous_coordinates.1 E (G (G b)) _ _ (alg_111 (hG.weight_lt_of_boundary_bound _).le (hFc (k + 1))) hm).2.1
    refine scaled_root_bound E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.le_iterate_of_growth 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := h_le_5286 ▸ h_le_2509.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, has_matrix_derivative_at_ratio, ha⟩
  have h_lt_673 : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) has_matrix_derivative_at_ratio).trans_lt (natDegree_derivative_lt hf1)
  have h_loc_15059 : log_derivative_valuation_condition O strict D a :=
    ih (G^[5] b) h_le_8493 hD' a (alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) hsa) hai (by omega)
  set IndependentResidueFamily := F.comp (X + C a) with h_le_3485
  have h_loc_22859 : IndependentResidueFamily = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [h_le_3485, hne_107, translate_prod_linear_factors]
  have h_loc_23519 : ∀ i, IndependentResidueFamily.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : IndependentResidueFamily = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [h_le_3485, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, IndependentResidueFamily.coeff j ≠ 0 → Alg_102 (G^[5] b) E.y (IndependentResidueFamily.coeff i / IndependentResidueFamily.coeff j) := by
    intro i j hj
    have hw : ∀ l, Alg_102 (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact alg_111 (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) (hFc k)
    have noe_100 : ∀ k, Bounded_1 (G^[4] b) (extend_polynomial_hom F.natDegree k) := by
      intro k
      refine bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ (bounded_extend_polynomial _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [h_le_5286]; omega
        _ ≤ G (G b) := linear_le_prime_power_window_1 hG _
        _ ≤ G^[4] b := hG.iterate_le_size_add_mul (i := 2) (by norm_num) le_rfl
    refine (exists_bihomogeneous_coordinates.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, noe_100 i, noe_100 j, ?_, ?_⟩
    · rw [aeval_shift_coeff]
      exact hj
    · rw [aeval_shift_coeff, aeval_shift_coeff, mul_div_cancel₀ _ hj]
  have h_ne_zero_950 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 h_ne_43.symm ((Valuation.zero_iff _).1 hva.symm)
  refine derivation_bound_of_close O strict D x a hx0 (hva.trans_lt hlt) ?_ h_loc_15059
  refine derivation_bound_of_not_mem simple exists_uniform_weight_relation O strict D (x - a) (R.map fun y => y - a) h_ne_zero_950 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact h_loc_21585 y hy
  · rw [← h_loc_22859]
    refine derivation_bound_of_coeff_ratios O strict D IndependentResidueFamily i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (h_loc_23519 i) (h_loc_23519 j)
    obtain ⟨hri, h_le_4856⟩ := integral_and_minpoly_degree hai h_lt_673 hmem
    exact ih (G^[5] b) h_le_8493 hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem number_field_abs_comparison : absolute_height_of_theta_locus_and_contraction := by
  intro simple exists_uniform_weight_relation mab_100 G G' blo_104 exists_bihomogeneous_coordinates scaled_root_bound stable_subspace_of_commuting_span E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : Num_100 G := blo_104.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (stable_subspace_of_commuting_span E g γ c x hc hxs hx).1
  refine valuation_polynomial_bound_9 simple exists_uniform_weight_relation mab_100 hG exists_bihomogeneous_coordinates scaled_root_bound stable_subspace_of_commuting_span E O hO c hc strict D (G g) g le_rfl
    (derivation_size_condition_of_subset_of_le ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ jump_1 G g := by
        refine hG.iterate_le_jump_2 ?_
        refine hG.up (hG.mat_101 (i := 2) (le_trans (by norm_num) (hG.thousand_le_majorant g))
          (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using blo_104.2 g

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
