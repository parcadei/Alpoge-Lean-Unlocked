import P.FieldRangeLeOfRatiosGenerate_M21187
import P.PolynomialSumRangeBound_M29911

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuations
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H.ValuedFieldIntegration finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem mem_of_pow_mem_3 {f : ℕ → ℕ} (k : ℕ) (h : IntegralSpecialization_1.Int_100 f) : IntegralSpecialization_1.Int_100 fun X => f X ^ k := SiegelGeometry.scalar_extension_condition_1.Int_100.pow k h
theorem eval_residue_eq_zero (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (eval_int_mv_polynomial w) a = 0) : p.eval₂ (eval_int_mv_polynomial fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, eval_int_mv_polynomial w (p.coeff k) ∈ A := fun k => aeval_mem_of_integral_coeffs A hw _
  rw [← place_val_zero φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, place_val_linear_combination φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [residue_congr_mul φ (m k) (pow_mem ha k), valuation_bound_of_curve_expansion φ ha]; exact congrArg (· * _) (place_aeval φ hw _).symm
theorem valuation_subring_mem_map (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ mem_valuation_subring_of_over w) :
    val φ a ∈ mem_valuation_subring_of_over fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := mem_iff_is_integral.1 h
  mem_iff_is_integral.2 ⟨p, m, eval_residue_eq_zero φ hw ha e⟩
theorem val_comp {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem is_unit_of_common_dvd {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem prod_le_two_pow_card_mul {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem exists_simultaneous_valuation_witness {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (IntegralSpecialization_1.Int_100.const (Fintype.card ι)).mul (mem_of_pow_mem_3 (Finset.univ.sup c) IntegralSpecialization_1.Int_100.analytic_at_matrix_of)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 power_growth_estimate_of_le_pow using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, padic_conjugate_estimate (prod_le_two_pow_card_mul fun i => padic_conjugate_estimate (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), power_growth_estimate_of_le_pow i⟩⟩

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : complex_coordinate_condition D.n ℝ}
abbrev graded_coordinate_value (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : complex_coordinate_condition D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x)
theorem map_aeval_of_commuting_algebra_maps (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (eval_int_mv_polynomial w)) (g := eval_int_mv_polynomial fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [eval_int_mv_polynomial]) f
theorem spec (hm : valuation_approximation_condition_2) (hz : complex_valuation_condition C ζ) (Λ : iterated_ratio_closure C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = graded_coordinate_value C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (dot_product_singleton_words : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = graded_coordinate_value C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.exists_ring_maps_with_nilpotent_images g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [map_aeval_of_commuting_algebra_maps, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← place_val_zero φ, ← z, place_aeval φ (Sum.forall.2 ⟨m1, dot_product_singleton_words⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem exists_polynomial_valuation_lift [IsAlgClosed K] (Λ : iterated_ratio_closure C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), polynomial_valuation_bound_3 q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (eval_int_mv_polynomial u) (V a) = 0 := by
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Λ.small c₀
  have e : j.comp (eval_int_mv_polynomial u) = eval_int_mv_polynomial (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_int_mv_polynomial, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (eval_int_mv_polynomial u))).mem_range_of_isRoot (bracket_quadratic_form_le.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact definable_formula_exists_arrays p hp p0 a)
  exact ⟨q, V, bracket_quadratic_form_le, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact definable_formula_exists_arrays p hp p0 a)⟩⟩
theorem observable_fiber_injective (Λ : iterated_ratio_closure C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem theta_congruence_of_odd_level (hm : valuation_approximation_condition_2) (number_field_evaluation_estimate : eval_zero_set_volume_zero) (hz : complex_valuation_condition C ζ) (m : ℕ) (G : ConvexEquivariantParametrization (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = graded_coordinate_value C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, iterated_ratio_closure C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : divisor_section_space_1 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = graded_coordinate_value C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← map_aeval_of_commuting_algebra_maps, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := exists_common_annihilating_polynomial fun c => G.int (some (some c))
  obtain ⟨c2, number_field_evaluation_estimate⟩ := number_field_evaluation_estimate G.n
  have y := (IntegralSpecialization_1.Int_100.analytic_at_matrix_of.add (IntegralSpecialization_1.Int_100.const c1)).add (IntegralSpecialization_1.Int_100.const G.M)
  obtain ⟨e, he⟩ := (IntegralSpecialization_1.Int_100.const G.M).add ((IntegralSpecialization_1.Int_100.analytic_at_matrix_of.mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of).mul (mem_of_pow_mem_3 c2 (((IntegralSpecialization_1.Int_100.const (m + 2)).add
    ((integral_lie_realization_map (integral_lie_realization_map y)).add (IntegralSpecialization_1.Int_100.const 1))).add (mem_of_pow_mem_3 m (mem_of_pow_mem_3 2 (IntegralSpecialization_1.Int_100.mul (mem_of_pow_mem_3 (Fintype.card (Fin (C.r 3)))
      ((IntegralSpecialization_1.Int_100.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := exists_polynomial_valuation_lift Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := bounded_integer_family_estimate G.bas (Y := Y + c1 + G.M) (polynomial_valuation_bound_mono hq' (by omega)) (polynomial_valuation_bound_mono hq (by omega)) G.pos
    (padic_conjugate_estimate Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(finite_place_sum.exists_complex_lattice_realization i).mono (by omega) (one_le_two_pow_1 _), mem_matrix_submodule _ i⟩) eq
  dsimp only at he
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ definable_coordinate_bounds Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have exists_homogeneous_polynomial_over_algebra : ∀ a, V a ∈ divisor_section_space_1 G.x := fun a => mem_section_of_nat_mul_mem (pow_pos G.pos (definable_coordinate_bounds Y')) (mem_field_of_mem_valuation_set (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : divisor_section_space_1 G.x →+* ℂ) a b, val φ (G.M ^ definable_coordinate_bounds Y' * (V a - V b)) = G.M ^ definable_coordinate_bounds Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [residue_congr_mul φ (pow_mem (natCast_mem _ _) _) (sub_mem (exists_homogeneous_polynomial_over_algebra a) (exists_homogeneous_polynomial_over_algebra b)), valuation_bound_of_curve_expansion φ (natCast_mem _ _), val_nat_cast,
      val_sub_1 φ (exists_homogeneous_polynomial_over_algebra a) (exists_homogeneous_polynomial_over_algebra b)]
  have sp := fun x a b => spec (x := x) (A := divisor_section_space_1 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (definable_coordinate_bounds (definable_coordinate_bounds Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (mem_valuation_subring_of_over G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ definable_coordinate_bounds Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : mem_valuation_subring_of_over G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (number_field_evaluation_estimate G.K G.x (Fin m) (fun a => G.M ^ definable_coordinate_bounds Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => bounded_algebraic_integer_mono ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((adjoin_finrank_le_card G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have partial_derivative_relations : ∀ (φ : divisor_section_space_1 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← place_aeval φ G.matrix_relation_of_mem, e, place_val_zero]
    obtain ⟨s, hs⟩ := exists_automorphism_of_minpoly_root_1 hz.1 (b := val φ (G.ξ (some none))) (by
      have := partial_derivative_relations φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [map_aeval_of_commuting_algebra_maps, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_comp φ s.toRingHom _).trans hs) (partial_derivative_relations _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.matrix_relation_of_mem _) exists_homogeneous_polynomial_over_algebra c
    by_contra! z
    refine ne (g.1.injective (observable_fiber_injective Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_comp, val_comp, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 power_growth_estimate_of_le_pow using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), padic_conjugate_estimate (finite_span_pow_mul_and_finrank_le Nat.lt_two_pow_self.le (prod_le_two_pow_card_mul n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.matrix_relation_of_mem _) exists_homogeneous_polynomial_over_algebra c
  have matrix_sequence_hom := is_unit_of_common_dvd (dvd_mul_right _ _) u
  have h_iff_61 : ∀ y : mem_valuation_subring_of_over G.x, val φ y ∈ O := fun y => mem_valuation_intersection_iff.1 (valuation_subring_mem_map φ (coordinate_mem_generated _) (mem_field_of_mem_valuation_set y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.cont_diff_and_polynomial_of_linear_generators i
    refine mem_atlas_of_linear_generators matrix_sequence_hom ?_
    rw [← val_nat_cast φ, ← residue_congr_mul φ (natCast_mem _ _) (coordinate_mem_generated _ i), ← hf]
    exact (place_aeval φ G.matrix_relation_of_mem f).symm ▸ aeval_mem_of_integral_coeffs O d f
  let ψ : mem_valuation_subring_of_over G.x →+* O := (φ.comp (Subring.inclusion fun _ => mem_field_of_mem_valuation_set)).codRestrict O fun y => val_of_cross_mul φ (mem_field_of_mem_valuation_set y.2) ▸ h_iff_61 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [val_of_cross_mul φ (mem_field_of_mem_valuation_set y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (power_growth_estimate_of_le_pow (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, matrix_sequence_hom, one_pow, one_mul, hg, hg]
    simpa [iterated_ratio_closure.exists_ring_maps_with_nilpotent_images] using h i))
  rw [SubringClass.coe_natCast, val_nat_cast] at this
  exact this.ne (is_unit_of_common_dvd ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)

theorem exists_embedding_transcendental_image (exists_injective_aeval_in_adjoin : subst_hom_valuation_extension) : continuous_measure_of_matrix_descent := by
  intro eqn hm number_field_evaluation_estimate D C ζ hz m
  choose ℒ l1 exists_square_decomposition_of_quartic exi_119 using fun w : Fin (C.r 3) × C.𝒯 3 => smooth_exterior_expression exists_injective_aeval_in_adjoin hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = graded_coordinate_value C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := exists_simultaneous_valuation_witness fun i : Σ w, ℒ w => theta_congruence_of_odd_level (c₀ := i.1.1) hm number_field_evaluation_estimate hz m i.2.1 (exists_square_decomposition_of_quartic _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((exists_square_decomposition_of_quartic _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((exists_square_decomposition_of_quartic _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = graded_coordinate_value C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := exi_119 (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c)⁻¹ (graded_coordinate_value C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine power_growth_estimate_of_le_pow x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (is_unit_of_common_dvd n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (is_integral_adjoin_iff_monic_eval_eq_zero (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end finite_scale_index.H.PolynomialValuations
