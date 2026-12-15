import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField Height witt_homogeneous_certificate SchemeFamilyOverRationals

namespace CoreHypotheses
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem place_condition_mul_unit {z : X} (h : is_unit_at z f) (h' : is_unit_at z g) : is_unit_at z (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem is_unit_at_pow {z : X} (h : is_unit_at z f) (n : ℕ) : is_unit_at z (f ^ n) :=
  ⟨pow_ne_zero n h.1, pow_mem h.2.1 n, by rw [← inv_pow]; exact pow_mem h.2.2 n⟩

theorem theta_eq_base_mul_eval (h : has_rational_function_value p f a) (h' : has_rational_function_value p g b) : has_rational_function_value p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem theta_evaluation_formula (h : has_rational_function_value p f a) (n : ℕ) : has_rational_function_value p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem exists_value_of_mem_local_ring (h : f ∈ localRing_1 (combine_projector_height_bounds p)) : ∃ a, has_rational_function_value p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem exists_nonzero_value_of_unit (hV : ded_100) (h : is_unit_at (combine_projector_height_bounds p) f) : ∃ a ≠ 0, has_rational_function_value p f a := by
  obtain ⟨φ, h1, h2⟩ := (hV X L p).1
  exact ⟨_, (h2 ⟨f, h.2.1⟩).2 h, (h1 _ _).2 ⟨_, rfl⟩⟩

theorem small (hP : sharp_mordell_count_condition) (Φ : EtaleMarkedSchemeFamily) (n N : ℕ) (S : Set Φ.K) (hS : S.Finite) (h : Φ.relative_scheme_condition_1 n) :
    ∃ c : ℕ, differential_matrix_point_principle Φ n N fun {E} _ _ φ x H => ∀ f ∈ S, ∀ α, has_rational_function_value (x.1 ≫ φ.i) f α →
      logHeight₁ α ≤ c * (H + finrank ℚ E) := by
  choose c hc using fun f => hP Φ n N f h
  refine ⟨hS.toFinset.sup c, fun E _ _ φ x y H h1 h2 h3 h4 h5 f hf α hα =>
    (hc f E φ x y H h1 h2 h3 h4 h5 α hα).trans ?_⟩
  have : c f ≤ hS.toFinset.sup c := Finset.le_sup (hS.mem_toFinset.2 hf)
  gcongr

theorem polynomial_triple_condition_mono {K : Type} [Field K] [Algebra K L] {S S' : Set L} (h : S ⊆ S') {m : ℕ} {s : L} {z : L × L × K} :
    polynomial_triple_condition_1 S m s z → polynomial_triple_condition_1 S' m s z :=
  Or.imp (fun t => ⟨h t.1, h t.2.1, h t.2.2⟩) fun t => ⟨h t.1, h t.2.1, h t.2.2⟩

end CoreHypotheses
open CoreHypotheses

theorem arithmetic_scheme_principle : lower_bound_condition := by
  classical
  intro hK hP hE hA hC Φ ν ν' s r k n N₀ ha hm hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.witt_valuation_condition Φ.X ν ν' Φ.log_abs_eq_neg_weight_mul_ord s r k cl hs
  obtain ⟨m₁, hm₁, μ, y, W, V, η, hW, hη⟩ := hA Φ.toSchemeFamilyOverRationals Φ.log_abs_eq_neg_weight_mul_ord Φ.f O cl cf ha hO
  obtain ⟨μ', U, P, hU, hcell⟩ := hC Φ
  let pull : ∀ j, (P j).A → Φ.K := fun j a => Φ.X.presheaf.germ (Φ.π ⁻¹ᵁ (P j).V) _ ((P j).le (P j).mem)
    (Φ.π.appLE (P j).V _ le_rfl a)
  obtain ⟨c, hc⟩ := small hP Φ n N₀ (Set.range (fun i => Φ.f (y i)) ∪ ⋃ j, pull j '' (P j).g)
    ((Set.finite_range _).union (Set.finite_iUnion fun j => (P j).finite.image _)) hm
  refine ⟨(μ + 1) * c, fun m₀ => ?_⟩
  obtain ⟨m, hmm⟩ : ∃ m, m = m₁ * (m₀ + 1) := ⟨_, rfl⟩
  have hm0 : m₀ < m := by nlinarith
  choose S hS hS' using fun j => (hcell j).2 m (by omega)
  have hunit : ∀ i, ∀ z ∈ W i, is_unit_at z (η i ^ (m₀ + 1) / Φ.log_abs_eq_neg_weight_mul_ord z ^ m) := fun i z hz => by
    rw [hmm, pow_mul, ← div_pow]
    exact is_unit_at_pow ((hη i).2.2.2.1 z hz).1 _
  have h_mem_816 : ∀ i z, Φ.π z ∈ V i → η i ^ (m₀ + 1) * Φ.f (y i) / (Φ.log_abs_eq_neg_weight_mul_ord z ^ m * Φ.f z) ∈ localRing_1 z := fun i z hz => by
    rw [hmm, pow_mul, mul_div_mul_comm, ← div_pow, pow_succ, mul_assoc]
    exact mul_mem (pow_mem ((hη i).2.2.2.2 z hz).1 _) ((hη i).2.2.2.2 z hz).2
  obtain ⟨N₁, hN⟩ := hK.witt_field_condition_2 Φ.toSchemeFamilyOverRationals _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * (η i ^ (m₀ + 1)) ^ k))
    (fun i j => S j (η i ^ (m₀ + 1) * Φ.f (y i))) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z ((hη i).1 hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (h_mem_816 i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm0, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x y₀ H h1 h2 h3 h4 h5 a b ha hb => ?_⟩
  replace hc := hc E φ x y₀ H h1 h2 h3 h4 h5
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.witt_field_condition E φ.C).1]
  have hw : combine_projector_height_bounds (x.1 ≫ φ.i) = φ.i x.exists_balanced_affine_rescaling := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = combine_projector_height_bounds φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.exists_balanced_affine_rescaling).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  have h0 : 0 ≤ (c : ℝ) * (H + finrank ℚ E) := by positivity
  have hle : (c : ℝ) * (H + finrank ℚ E) ≤ ((μ + 1) * c : ℕ) * (H + finrank ℚ E) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) h0
    push_cast
    linarith
  obtain ⟨τ, κ, l, hτ, hl, hκ, h_loc_2874⟩ := hK.witt_number_field_condition _ E φ x
  obtain ⟨l₀, hl₀, local_valuation_transfer_of_variable_family⟩ := hK.witt_base_field_condition Φ.X ν ν' Φ.log_abs_eq_neg_weight_mul_ord s r k cl hs E _ a b m ha hb
  choose Z int_109 hZ' h_loc_14667 using fun j => hM j E φ τ κ _ (h0.trans hle) hκ fun g hg γ hγ => by
    have hx : combine_projector_height_bounds (x.1 ≫ φ.i) ∈ Φ.π ⁻¹ᵁ (P j).V := by
      rw [hw]
      change Φ.π _ ∈ (P j).V
      rw [hπ]
      exact hγ.1
    refine (hc (pull j g) (Or.inr (Set.mem_iUnion.2 ⟨j, g, hg, rfl⟩)) γ ?_).trans hle
    refine ((hK.dedekind_integrality _ E _).2.1 _ _ _ _ hx).2 ((((hK.homogeneous_scheme_condition _ _ E).1 _).2.2 _ _ _ _ g γ hx).2 ?_)
    rw [ht]
    exact hγ
  have hfw : is_unit_at (combine_projector_height_bounds (x.1 ≫ φ.i)) (Φ.f (combine_projector_height_bounds (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := exists_nonzero_value_of_unit (f := (Φ.f (combine_projector_height_bounds (x.1 ≫ φ.i)))⁻¹) hK.dedekind_integrality
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // combine_projector_height_bounds (x.1 ≫ φ.i) ∈ W i}, ∃ η' A e, e ≠ 0 ∧ has_rational_function_value (x.1 ≫ φ.i) (Φ.f (y i)) e ∧
      has_rational_function_value φ.q (η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' ∧
      has_rational_function_value (x.1 ≫ φ.i) (η i ^ (m₀ + 1) / Φ.log_abs_eq_neg_weight_mul_ord (combine_projector_height_bounds (x.1 ≫ φ.i)) ^ m) A ∧
      Wei_100 x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * e * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z,
        η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (φ.i z) ^ m ∈ localRing_1 (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have wed_100 : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.exists_balanced_affine_rescaling, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (mul_mem (h_mem_816 i _ wed_100) hu.2.1) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals (φ.i z)).1
      rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, div_pow, inv_pow]
      field_simp
    obtain ⟨η', complex_coordinates⟩ := exists_value_of_mem_local_ring (p := φ.q) (f := η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (combine_projector_height_bounds φ.q) ^ m) (by
      rw [show combine_projector_height_bounds φ.q = _ from (hK.log_data _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, h_ne_zero_861, hA⟩ := exists_nonzero_value_of_unit hK.dedekind_integrality (hunit i _ hi)
    obtain ⟨e, he0, he⟩ := exists_nonzero_value_of_unit hK.dedekind_integrality (place_condition_mul_unit ((hη i).2.2.2.1 _ hi).2 hfw)
    rw [div_mul_cancel₀ _ hfw.1] at he
    refine ⟨η', A, e, he0, he, complex_coordinates, hA, h_loc_2874 _ m _ _ _ hr complex_coordinates ?_ (mul_ne_zero (mul_ne_zero h_ne_zero_861 he0) (pow_ne_zero _ hε))⟩
    convert theta_eq_base_mul_eval (theta_eq_base_mul_eval hA he) (theta_evaluation_formula hε' m) using 1
    have := hfw.1
    have := (hK.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals (combine_projector_height_bounds (x.1 ≫ φ.i))).1
    rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, div_pow, inv_pow]
    field_simp
  choose η' A e he0 he complex_coordinates hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * e i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, Finset.univ.image e, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => int_109 j), fun z hz => ?_, by simpa using he0, ?_,
    fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := hZ' j z hz
    exact ⟨t1, t2, matrix_submodule_bound_combined.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)), integral_base_of_positive_level⟩
  · refine (Finset.sum_le_card_nsmul _ _ (c * (H + finrank ℚ E) : ℝ) fun w hw => ?_).trans ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hc _ (Or.inl ⟨i, rfl⟩) _ (he i)
    · have : (Finset.univ.image e).card ≤ μ + 1 := Finset.card_image_le.trans
        ((Fintype.card_subtype_le _).trans (by simp))
      rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      gcongr
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨_, Finset.mem_image_of_mem e (Finset.mem_univ ⟨i, hi⟩), j (y i), fun i' => ?_⟩,
      fun β' hβ' is_unit_of_matrix_base_change => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := local_valuation_transfer_of_variable_family _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      have abv_100 : A ⟨i, hi⟩ * e ⟨i, hi⟩ * ε ^ m * l ^ m / e ⟨i, hi⟩ = A ⟨i, hi⟩ * (ε ^ m * l ^ m) := by
        have := he0 ⟨i, hi⟩
        field_simp
      dsimp only
      rw [abv_100, mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' is_unit_of_matrix_base_change hq
      obtain ⟨z, hz, hz'⟩ := h_loc_14667 j' β' _ _ hβ' hj' (complex_coordinates ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, polynomial_triple_condition_mono ?_ hz'⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
