import P.DerivationCoordinateValuation_M33852

set_option autoImplicit false

namespace finite_scale_index.dist_le_of_observable_family_close.T

theorem newton_iterate_idempotent_congruences {B : Type*} [CommRing B] {π e e' : B} (h : π ∣ e ^ 2 - e) (h' : π ∣ e - e') (N : B → B)
    (hN : ∀ x, N x = 3 * x ^ 2 - 2 * x ^ 3) (m : ℕ) :
    π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e ∧
      π ^ (m + 1) ∣ N^[m + 1] e - N^[m] e := by
  have st : ∀ x, N x - x = (x ^ 2 - x) * (1 - 2 * x) := fun x => by rw [hN]; ring
  suffices H : π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e from
    ⟨H.1, H.2.1, H.2.2, by rw [Function.iterate_succ_apply', st]; exact H.1.mul_right _⟩
  induction m with
  | zero => simpa using ⟨h, h'⟩
  | succ m ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize N^[m] e = x at *
    generalize N^[m] e' = y at *
    obtain rfl : y = x - π ^ (m + 1) * b := by rw [← hb]; ring
    refine ⟨⟨π ^ m * a ^ 2 * (4 * x ^ 2 - 4 * x - 3), ?_⟩, ⟨π ^ m * b * (-6 * a - 3 * b + 6 * x * b - 2 * π ^ (m + 1) * b ^ 2), ?_⟩,
      π ^ m * a * (1 - 2 * x) + c, ?_⟩
    · rw [hN]; linear_combination (4 * x ^ 2 - 4 * x - 3) * (x ^ 2 - x + π ^ (m + 1) * a) * ha
    · rw [hN, hN]; linear_combination (-6 * π ^ (m + 1) * b) * ha
    · linear_combination st x + (1 - 2 * x) * ha + hc

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

theorem witt_character_coeff_bound {R : Subring F} [IsIntegrallyClosedIn R F] {x : L} (h : IsIntegral R x) : Algebra.trace F L x ∈ R := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L := F) h)
  exact hy ▸ y.2

omit [FiniteDimensional F L] in
theorem is_integral_of_subalgebra_inclusion {R R' : Subring F} (l : R ≤ R') {x : L} (h : IsIntegral R x) : IsIntegral R' x :=
  h.map_of_comp_eq (Subring.inclusion l) (RingHom.id L) rfl

omit [FiniteDimensional F L] in
theorem exists_common_field_of_same_relations {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Finite ι] (V : ValuationSubring k) (B : Subring A)
    (hV : ∀ c ∈ V, algebraMap k A c ∈ B) (y : ι → A) (den : ∀ i, ∃ c : k, c ≠ 0 ∧ c • y i ∈ B) :
    ∃ d ∈ V, d ≠ 0 ∧ ∀ i, d • y i ∈ B := by
  choose c c0 hc using den
  obtain ⟨d, d0, hd⟩ := small V (fun o : Option ι => o.elim 1 c) fun o => by cases o <;> simp [c0]
  refine ⟨d, (V.valuation_le_one_iff _).mp (by simpa using hd none), d0, fun i => ?_⟩
  rw [← div_mul_cancel₀ d (c0 i), mul_smul, Algebra.smul_def]
  exact mul_mem (hV _ ((V.valuation_le_one_iff _).mp (by rw [map_div₀]; exact div_le_one_of_le₀ (hd (some i)) zero_le'))) (hc i)

theorem integrally_closed_valuation_comparison {k : Type*} [Field k] [IsAlgClosed k] [Algebra k F] [Algebra k L] [IsScalarTower k F L] [Algebra.IsSeparable F L]
    (V : ValuationSubring k) (O R R' : Subring F) [IsIntegrallyClosedIn O F] [IsIntegrallyClosedIn R F]
    [IsIntegrallyClosedIn R' F] [IsFractionRing R F] (l : R ≤ O) (l' : R' ≤ O) (hV : ∀ c ∈ V, algebraMap k F c ∈ O)
    (den : ∀ a : F, ∃ c : k, c ≠ 0 ∧ c • a ∈ O)
    (scalar_tower_polynomial_comparison : ∀ W : Submodule k F, W.FG → ∀ f : F →ₗ[k] k, ∃ c, ∀ y ∈ W, y ∈ O → V.valuation (f y) ≤ V.valuation c)
    (level_presentation_criterion : ∀ b : L, IsIntegral R b → ∃ c : F, IsIntegral R' (c • b) ∧ ∃ W : Submodule k F, W.FG ∧ ∀ η ∈ V, ∀ a ∈ R, ∀ a' ∈ R',
      ∀ o ∈ O, c * a - a' = η • o → ∃ w ∈ W, ∃ o' ∈ O, a - w = η • o')
    {π : k} (h_loc_21154 : π ≠ 0) (h_arg_14692 : π ∈ V) (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε)
    {e e' : L} (he : IsIntegral R e) (lie_bracket_eq_zero_of_ne : IsIntegral R' e') (h : IsIntegral O (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral O (π⁻¹ • (e - e'))) : IsIntegral O (π⁻¹ • e) ∨ IsIntegral O (π⁻¹ • (e - 1)) := by
  classical
  set B := (integralClosure O L).toSubring
  have graded_family_property : ∀ a ∈ O, ∀ y ∈ B, a • y ∈ B := fun a ha y hy => IsIntegral.smul (⟨a, ha⟩ : O) hy
  have fiber_reduction_term : ∀ c ∈ V, algebraMap k L c ∈ B := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F L, Algebra.algebraMap_eq_smul_one]; exact graded_family_property _ (hV c hc) _ (one_mem _)
  have witt_lift_binary_variable_weight : ∀ c ∈ V, ∀ y ∈ B, c • y ∈ B := fun c hc y hy => Algebra.smul_def c y ▸ mul_mem (fiber_reduction_term c hc) hy
  let ϖ : B := ⟨_, fiber_reduction_term π h_arg_14692⟩
  have commuting_span_involution_bound : ∀ (m : ℕ) (w : B), (ϖ ^ m * w).1 = (π ^ m) • w.1 := fun m w => by rw [Algebra.smul_def, map_pow]; rfl
  have exists_monic_division_degree_bound : ∀ x : B, π⁻¹ • x.1 ∈ B → ϖ ∣ x := fun x hx =>
    ⟨⟨_, hx⟩, Subtype.ext (by rw [← pow_one ϖ, commuting_span_involution_bound, pow_one, smul_inv_smul₀ h_loc_21154])⟩
  let N : B → B := fun x => 3 * x ^ 2 - 2 * x ^ 3
  set E : B := ⟨e, is_integral_of_subalgebra_inclusion l he⟩
  set E' : B := ⟨e', is_integral_of_subalgebra_inclusion l' lie_bracket_eq_zero_of_ne⟩
  have it := newton_iterate_idempotent_congruences (e := E) (e' := E') (exists_monic_division_degree_bound _ h) (exists_monic_division_degree_bound _ h') N fun _ => rfl
  have analytic_family_at : ∀ (S : Subring F) (x : B), IsIntegral S x.1 → ∀ m, IsIntegral S (N^[m] x).1 := fun S x hx m => by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((isIntegral_natCast 3).mul (ih.pow 2)).sub ((isIntegral_natCast 2).mul (ih.pow 3))
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral R F L
  have add_le_of_power_bounds : ∀ i, b i ∈ B := fun i => is_integral_of_subalgebra_inclusion l (hb i)
  obtain ⟨u, ex⟩ : ∃ u : s → L, ∀ x : L, x = ∑ i, Algebra.trace F L (x * b i) • u i :=
    ⟨(Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b, fun x => by
      conv_lhs => rw [← ((Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b).sum_repr x]
      simp only [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]⟩
  have h_loc_6608 : ∀ y : L, ∃ c : k, c ≠ 0 ∧ c • y ∈ B := fun y => by
    obtain ⟨d, -, d0, hd⟩ := exists_common_field_of_same_relations V O hV (b.repr y) fun i => den _
    refine ⟨d, d0, ?_⟩
    rw [← b.sum_repr y, Finset.smul_sum]
    exact sum_mem fun i _ => smul_assoc d (b.repr y i) (b i) ▸ graded_family_property _ (hd i) _ (add_le_of_power_bounds i)
  let t : s → F →ₗ[k] L := fun i => (LinearMap.toSpanSingleton F L (u i)).restrictScalars k
  choose c hc W fg hW using fun i => level_presentation_criterion _ (hb i)
  obtain ⟨d, double_variable_polynomial, d0, hd⟩ := exists_common_field_of_same_relations V B fiber_reduction_term u fun i => h_loc_6608 _
  obtain ⟨ε, ε0, hε⟩ := exists_polynomial_comparison V B fiber_reduction_term h_loc_6608 (fun W fg f => by
    obtain ⟨c, hc⟩ := (derivation_coordinate_valuation V {y // y ∈ W ∧ y ∈ B}).sum_mem (t := Finset.univ)
      (f := fun i y => f (Algebra.trace F L (y.1 * b i) • u i)) fun i _ => by
        obtain ⟨c, hc⟩ := scalar_tower_polynomial_comparison _ (fg.map (((Algebra.trace F L).comp (LinearMap.mulRight F (b i))).restrictScalars k)) (f.comp (t i))
        exact ⟨c, fun y => hc _ ⟨y, y.2.1, rfl⟩ (witt_character_coeff_bound (mul_mem y.2.2 (add_le_of_power_bounds i)))⟩
    exact ⟨c, fun y h h' => by simpa only [Finset.sum_apply, ← map_sum, ← ex] using hc ⟨y, h, h'⟩⟩)
    (Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i))
    ((Submodule.fg_span_singleton _).sup (Submodule.fg_iSup _ fun i => (fg i).map _)) h_loc_21154
  obtain ⟨ε', h_arg_1632, hε'⟩ := small V ![ε, 1] (by simp [Fin.forall_fin_two, ε0])
  obtain ⟨m, hm⟩ := arch (ε' * d) (mul_ne_zero h_arg_1632 d0)
  have h_lt_1035 : V.valuation (π ^ m / d) < V.valuation ε' := by
    rwa [map_div₀, div_lt_iff₀ (V.valuation.pos_iff.mpr d0), ← map_mul]
  have h_loc_1477 : π ^ m / d ∈ V := (V.valuation_le_one_iff _).mp (h_lt_1035.le.trans (by simpa using hε' 1))
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -⟩ := it m
  replace h₁ : (N^[m] E).1 ^ 2 - (N^[m] E).1 = _ := (congrArg Subtype.val h₁).trans (commuting_span_involution_bound ..)
  replace h₂ : (N^[m] E).1 - (N^[m] E').1 = _ := (congrArg Subtype.val h₂).trans (commuting_span_involution_bound ..)
  replace h₃ : (N^[m] E).1 - e = algebraMap k L π * a₃ := congrArg Subtype.val h₃
  choose w siegel_family_bound o h_loc_24446 ho using fun i => hW i _ (pow_mem h_arg_14692 (m + 1)) _ (witt_character_coeff_bound ((analytic_family_at R E he m).mul (hb i))) _
    (witt_character_coeff_bound ((analytic_family_at R' E' lie_bracket_eq_zero_of_ne m).mul (hc i))) _ (witt_character_coeff_bound (mul_mem a₂.2 (is_integral_of_subalgebra_inclusion l' (hc i)) : _ ∈ B)) (by
      rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, ← map_sub, ← sub_mul, h₂, smul_mul_assoc, LinearMap.map_smul_of_tower])
  have chart_repr_eventually_eq_comp : ∑ i, o i • d • u i ∈ B := sum_mem fun i _ => graded_family_property _ (h_loc_24446 i) _ (hd i)
  have h_mem_1595 := (N^[m] E).2
  have projection_option_family : (N^[m] E).1 - π • (π ^ m / d) • ∑ i, o i • d • u i ∈ Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i) := by
    rw [ex (N^[m] E).1, smul_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.mem_sup_right (Submodule.sum_mem_iSup fun i => ⟨w i, siegel_family_bound i, ?_⟩)
    rw [smul_comm (o i), smul_smul, mul_assoc, div_mul_cancel₀ _ d0, ← pow_succ', ← smul_assoc, ← ho, ← sub_smul, sub_sub_cancel]
    rfl
  generalize (N^[m] E).1 = x at *
  generalize ∑ i, o i • d • u i = g at *
  have h_loc_10459 := witt_lift_binary_variable_weight _ h_loc_1477 _ chart_repr_eventually_eq_comp
  have shifted_entries_eq_blocks := sub_mem h_mem_1595 (witt_lift_binary_variable_weight _ h_arg_14692 _ h_loc_10459)
  have pi : algebraMap k L π⁻¹ * algebraMap k L π = 1 := by rw [← map_mul, inv_mul_cancel₀ h_loc_21154, map_one]
  have exists_continuous_polynomial_divided_difference : algebraMap k L (π ^ m / d) * algebraMap k L d = algebraMap k L π ^ m := by
    rw [← map_mul, div_mul_cancel₀ _ d0, map_pow]
  refine (hε _ projection_option_family _ (sub_mem projection_option_family (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))) shifted_entries_eq_blocks (sub_mem shifted_entries_eq_blocks (one_mem _)) _
    (h_lt_1035.trans_le (hε' 0)) ⟨_, witt_lift_binary_variable_weight _ h_arg_14692 _ (sub_mem (witt_lift_binary_variable_weight _ double_variable_polynomial _ a₁.2) (mul_mem chart_repr_eventually_eq_comp (add_mem h_mem_1595 (sub_mem shifted_entries_eq_blocks (one_mem _))))), ?_⟩).imp
    (fun k => ?_) fun k => ?_
  · simp only [Algebra.smul_def, map_pow] at h₁ ⊢
    linear_combination h₁ - algebraMap k L π * a₁ * exists_continuous_polynomial_divided_difference
  all_goals
    have := sub_mem (add_mem k h_loc_10459) a₃.2
    refine (show _ ∈ B from Set.mem_of_eq_of_mem ?_ this)
    simp only [Algebra.smul_def]
    linear_combination -algebraMap _ L π⁻¹ * h₃ + (algebraMap _ L (π ^ m / d) * g - a₃) * pi

end finite_scale_index.dist_le_of_observable_family_close.T
