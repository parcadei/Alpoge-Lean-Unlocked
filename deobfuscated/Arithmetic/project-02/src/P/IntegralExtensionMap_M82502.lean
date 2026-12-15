import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace ValuationRestriction_9

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem prime_ideal_extension_of_kernel [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem is_algebraic_over_adjoin_transcendence_basis [IsCurveFunctionField k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : IsCurveFunctionField k F).group_scheme_of_fiber_conditions
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem polynomial_order_of_no_constant_zero [IsCurveFunctionField k F] [IsAlgClosed k] (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero)
    (P : Place_1 k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (Polynomial.aeval g q) = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C]
    exact ⟨(map_ne_zero _).mpr hc, hC k F P _ hc⟩
  | succ n ih =>
    intro q hn hq
    have h_loc_21260 : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q h_loc_21260
    have height_ratio_le := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at height_ratio_le
      exact hq height_ratio_le.symm
    have exists_weighted_homogeneous_monic_relation : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [height_ratio_le, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ exists_weighted_homogeneous_monic_relation hq'
    rw [← height_ratio_le, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem exists_constant_sub_order_pos [IsCurveFunctionField k F] (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hP : polynomial_extension_condition_13) (P : Place_1 k F) {g : F} (hg : P.finrank_le_sum_local_contributions 0 g) :
    ∃ c : k, P.finrank_le_sum_local_contributions 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : IsCurveFunctionField k F).is_alg_closed
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := prime_ideal_extension_of_kernel halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have mem_bot_of_is_algebraic : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have eva_108 : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.finrank_le_sum_local_contributions 0 (g - algebraMap k F c) := P.local_bound_sub hM hA hg (P.constant_regular_at_place hC c)
    have h2 := (P.filtration_iff_le_valuation eva_108).mp h0
    have h3 : ¬ 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨eva_108, by omega⟩
  have := is_algebraic_over_adjoin_transcendence_basis (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.exists_bounded_homogeneous_reduction
  have h_loc_16179 : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have tan_101 : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a : F) = 0
    rw [← hq]
    exact polynomial_order_of_no_constant_zero hM hC P mem_bot_of_is_algebraic _ q rfl tan_101
  have hz := P.rec_101 hP
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have h_mem_588 : P.finrank_le_sum_local_contributions (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.exists_bounded_homogeneous_reduction ^ i) := by
    apply P.local_bound_sum hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := h_loc_16179 (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ h_loc_8439), hci.2, P.valuation_exponent_pow hM h_loc_8439, hz]
    omega
  have hcj := h_loc_16179 (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.local_bound_neg hM h_mem_588
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ h_loc_8439) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ h_loc_8439), hcj.2, P.valuation_exponent_pow hM h_loc_8439, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem integral_extension_map (hE : field_base_change_condition_1 k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem exists_basis_combination_of_mem_adjoin {ι : Type} (b : Module.Basis ι k k') {r : F'}
    (hr : r ∈ Algebra.adjoin k' (Set.range (algebraMap F F'))) :
    ∃ φ : ι →₀ F, r = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ := by
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F')
  have hrange : r ∈ Set.range f := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [f]⟩
    · intro c
      exact ⟨c ⊗ₜ 1, by simp [f]⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add f u v⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
  obtain ⟨x, rfl⟩ := hrange
  obtain ⟨φ, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨φ, ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp [f, Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm]

private theorem exists_ratio_of_linear_combinations (hE : field_base_change_condition_1 k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := exists_basis_combination_of_mem_adjoin b hr
  obtain ⟨ψ, rfl⟩ := exists_basis_combination_of_mem_adjoin b hs
  exact ⟨φ, ψ, rfl⟩

private def place_subalgebra (P : Place_1 k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.coefficient_map_eq }

private theorem map_linear_combination_scalar_extension {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem exists_place_extension [IsCurveFunctionField k F] [IsCurveFunctionField k' F'] (hM : intermediate_field_polynomial_condition_52)
    (hC : place_order_of_nonzero_constant_eq_zero) (h_mem_862 : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) (hE : field_base_change_condition_1 k F k' F')
    (P : Place_1 k F) : ∃ P' : Place_1 k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := integral_extension_map (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (place_subalgebra P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have h_loc_24641 : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have coordinate_height_bound_one : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := P.rec_101 hP
  have h_loc_8439 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hP
  have h_mem_1236 : P.exists_bounded_homogeneous_reduction ∈ P.R := (h_mem_862 k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.exists_bounded_homogeneous_reduction, hRA _ h_mem_1236⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have bounded_field_representation_one : algebraMap F F' P.exists_bounded_homogeneous_reduction * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : place_subalgebra P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.exists_bounded_homogeneous_reduction • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [map_linear_combination_scalar_extension, b.linearCombination_repr, map_one, map_smul, ← bounded_field_representation_one, hfx,
        Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i))
          (fun _ => zero_smul _ _), Algebra.smul_def, Finsupp.mul_sum, Finsupp.mul_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring
    have heq := hli hlc
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : b.repr 1 = 0 := Finsupp.ext h
      exact one_ne_zero ((b.repr.map_eq_zero_iff).mp this)
    have hzi := congrArg (fun ψ => ψ i) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, φ'] at hzi
    have h_mem_219 : ((φ i : place_subalgebra P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : place_subalgebra P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have has_independent_restrictions := (h_mem_862 k F P _).mp h_mem_219
      have h1 := hM k F P _ _ h_loc_8439 h0
      rw [hzi, hC k F P _ hi] at h1
      rcases has_independent_restrictions with h | h
      · exact h0 h
      · omega
  obtain ⟨V, h_loc_752, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_mem_830 : ∀ y ∈ A, y ∈ V := fun y hy => h_loc_752 hy
  have hzV : algebraMap F F' P.exists_bounded_homogeneous_reduction ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have h_loc_1977 : (algebraMap F F' P.exists_bounded_homogeneous_reduction)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr h_loc_8439)
    · exact h
  refine ⟨⟨V, fun c => h_mem_830 _ (h_loc_24641 c), fun h => h_loc_1977 (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => h_mem_830 _ (hRA g hg)⟩
  by_contra h_loc_23712
  have h_loc_8662 : ¬ P.finrank_le_sum_local_contributions 0 g := fun h => h_loc_23712 ((h_mem_862 k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => h_loc_8662 (Or.inl h)
  have hneg : P.valuation_pow_degree_le_of_total_degree_le g < 0 := by
    by_contra h
    exact h_loc_8662 (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.valuation_pow_degree_le_of_total_degree_le g = -((m : ℤ) + 1) := ⟨(-P.valuation_pow_degree_le_of_total_degree_le g - 1).toNat, by omega⟩
  have hu0 : g * P.exists_bounded_homogeneous_reduction ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ h_loc_8439)
  have hu : P.valuation_pow_degree_le_of_total_degree_le (g * P.exists_bounded_homogeneous_reduction ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ h_loc_8439), P.valuation_exponent_pow hM h_loc_8439, hm, coordinate_height_bound_one]
    push_cast
    ring
  have h_mem_55 : (g * P.exists_bounded_homogeneous_reduction ^ (m + 1))⁻¹ ∈ P.R :=
    (h_mem_862 k F P _).mpr (Or.inr (by rw [P.valuation_exponent_inv_3 hM hu0, hu]; norm_num))
  have local_valuation_transfer_of_variable_family : (P.exists_bounded_homogeneous_reduction)⁻¹ = g * P.exists_bounded_homogeneous_reduction ^ m * (g * P.exists_bounded_homogeneous_reduction ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply h_loc_1977
  rw [← map_inv₀, local_valuation_transfer_of_variable_family, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (h_mem_830 _ (hRA _ h_mem_1236)) m)) (h_mem_830 _ (hRA _ h_mem_55))



section UniformSectionFrameBounds

variable [IsCurveFunctionField k F] [IsCurveFunctionField k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k' F'] in
private theorem valuation_ring_comparison {P' : Place_1 k' F'} {P : Place_1 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem order_zero_base_change (hM : intermediate_field_polynomial_condition_52) (h_mem_862 : intermediate_field_polynomial_principle) {P' : Place_1 k' F'}
    {P : Place_1 k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.valuation_pow_degree_le_of_total_degree_le u = 0) : P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (h_mem_862 k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (h_mem_862 k F P _).mpr (Or.inr (by rw [P.valuation_exponent_inv_3 hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((h_mem_862 k' F' P' _).mp ((valuation_ring_comparison h).mpr hu1)).resolve_left hu'
  have h2 := ((h_mem_862 k' F' P' _).mp ((valuation_ring_comparison h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.valuation_exponent_inv_3 hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuation_map_eq_uniformizer (hM : intermediate_field_polynomial_condition_52) (h_mem_862 : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) {P' : Place_1 k' F'}
    {P : Place_1 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' P.exists_bounded_homogeneous_reduction) * P.valuation_pow_degree_le_of_total_degree_le f := by
  have hz := P.homogeneous_reduction_ne_zero hP
  have coordinate_height_bound_one := P.rec_101 hP
  set m := P.valuation_pow_degree_le_of_total_degree_le f
  have hu : f * P.exists_bounded_homogeneous_reduction ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.valuation_pow_degree_le_of_total_degree_le (f * P.exists_bounded_homogeneous_reduction ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.valuation_exponent_zpow_1 hM hz, coordinate_height_bound_one]; ring
  have hfe : f = (f * P.exists_bounded_homogeneous_reduction ^ (-m)) * P.exists_bounded_homogeneous_reduction ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.exists_bounded_homogeneous_reduction ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    order_zero_base_change hM h_mem_862 h hu hu0, map_zpow₀, P'.valuation_exponent_zpow_1 hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem uniformizer_valuation_property (hM : intermediate_field_polynomial_condition_52) (h_mem_862 : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) {P' : Place_1 k' F'}
    {P : Place_1 k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' P.exists_bounded_homogeneous_reduction) := by
  have hz := P.homogeneous_reduction_ne_zero hP
  have coordinate_height_bound_one := P.rec_101 hP
  have hz' : algebraMap F F' P.exists_bounded_homogeneous_reduction ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.exists_bounded_homogeneous_reduction ∈ P.R := (h_mem_862 k F P _).mpr (Or.inr (by rw [coordinate_height_bound_one]; norm_num))
  have h0 := ((h_mem_862 k' F' P' _).mp ((valuation_ring_comparison h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' P.exists_bounded_homogeneous_reduction) = 0 := by omega
  have hinv : algebraMap F F' P.exists_bounded_homogeneous_reduction⁻¹ ∈ P'.R := by
    refine (h_mem_862 k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.valuation_exponent_inv_3 hM hz', he]; simp
  have := ((h_mem_862 k F P _).mp ((valuation_ring_comparison h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.valuation_exponent_inv_3 hM hz, coordinate_height_bound_one] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem pole_bound_base_change (hM : intermediate_field_polynomial_condition_52) (h_mem_862 : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) {P' : Place_1 k' F'}
    {P : Place_1 k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.finrank_le_sum_local_contributions 1 f) :
    P'.finrank_le_sum_local_contributions 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [valuation_map_eq_uniformizer hM h_mem_862 hP h h0]
  have := uniformizer_valuation_property hM h_mem_862 hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem finite_support_local_bound (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (h_mem_862 : intermediate_field_polynomial_principle)
    (hP : polynomial_extension_condition_13) {P' : Place_1 k' F'} {P : Place_1 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.finrank_le_sum_local_contributions 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.valuation_pow_degree_le_of_total_degree_le (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.valuation_pow_degree_le_of_total_degree_le (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => exists_constant_sub_order_pos hM hA hC hP P (hφ i)
  set y := Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ
  set C : k' := ∑ i ∈ φ.support, a i • b i
  set D : F' := ∑ i ∈ φ.support, (φ i - algebraMap k F (a i)) • algebraMap k' F' (b i)
  have hy : y = algebraMap k' F' C + D := by
    simp only [y, C, D, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (a i) (b i), map_mul, ← IsScalarTower.algebraMap_apply k k' F',
      IsScalarTower.algebraMap_apply k F F', Algebra.smul_def, Algebra.smul_def, map_sub]
    ring
  have haj : a j ≠ 0 := by
    intro h0
    have := ha j
    rw [h0, map_zero, sub_zero] at this
    have := this.resolve_left hj
    omega
  have analytic_geometry : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.finrank_le_sum_local_contributions 1 D := by
    refine P'.local_bound_sum hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.place_bound_const_mul hM (pole_bound_base_change hM h_mem_862 hP h (ha i)) (P'.constant_regular_at_place hC (b i))
  have hnot : ¬ P'.finrank_le_sum_local_contributions 1 y := by
    intro hy1
    have h2 : P'.finrank_le_sum_local_contributions 1 (algebraMap k' F' C) := by
      have := P'.local_bound_sub hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact analytic_geometry (P'.constant_eq_zero_of_vanishing hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have has_independent_restrictions : P'.finrank_le_sum_local_contributions 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.constant_regular_at_place hC C) (P'.place_order_antitone (by norm_num) hD)
  have h1 := has_independent_restrictions.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.valuation_pow_degree_le_of_total_degree_le y := fun h' => hnot (Or.inr h')
  omega

private theorem exists_common_valuation_order (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (h_mem_862 : intermediate_field_polynomial_principle)
    (hP : polynomial_extension_condition_13) {P' : Place_1 k' F'} {P : Place_1 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.finrank_le_sum_local_contributions m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.valuation_pow_degree_le_of_total_degree_le (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' P.exists_bounded_homogeneous_reduction) * m := by
  have eva_108 : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, stable_subspace_of_commuting_span⟩ := φ.support.exists_min_image (fun i => P.valuation_pow_degree_le_of_total_degree_le (φ i)) eva_108
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.valuation_pow_degree_le_of_total_degree_le (φ j)
  have has_independent_restrictions : ∀ i, P.finrank_le_sum_local_contributions m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (stable_subspace_of_commuting_span i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.homogeneous_reduction_ne_zero hP
  have coordinate_height_bound_one := P.rec_101 hP
  have h_le_1494 : P.valuation_pow_degree_le_of_total_degree_le (P.exists_bounded_homogeneous_reduction ^ (-m)) = -m := by rw [P.valuation_exponent_zpow_1 hM hz, coordinate_height_bound_one]; ring
  set ψ := (P.exists_bounded_homogeneous_reduction ^ (-m)) • φ
  have hψ : ∀ i, P.finrank_le_sum_local_contributions 0 (ψ i) := by
    intro i
    have := P.place_bound_const_mul hM (Or.inr h_le_1494.ge : P.finrank_le_sum_local_contributions (-m) (P.exists_bounded_homogeneous_reduction ^ (-m))) (has_independent_restrictions i)
    simpa [ψ] using this
  have h_loc_6142 : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have h_loc_11121 : P.valuation_pow_degree_le_of_total_degree_le (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, h_le_1494]; ring
  obtain ⟨hy0, hy⟩ := finite_support_local_bound b hM hA hC h_mem_862 hP h ψ hψ j h_loc_6142 h_loc_11121
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.exists_bounded_homogeneous_reduction ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have h_mem_160 : P.exists_bounded_homogeneous_reduction ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, has_independent_restrictions, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr h_mem_160) hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr h_mem_160) hy0, hy,
      valuation_map_eq_uniformizer hM h_mem_862 hP h h_mem_160, P.valuation_exponent_zpow_1 hM hz, coordinate_height_bound_one]
    ring

omit [IsCurveFunctionField k F] in
private theorem valuation_exponent_unique {φ : ι →₀ F} {P : Place_1 k F} {m n : ℤ}
    (hm : (∀ i, P.finrank_le_sum_local_contributions m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (φ j) = m)
    (hn : (∀ i, P.finrank_le_sum_local_contributions n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem valuation_uniformizer_of_comap (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (h_mem_862 : intermediate_field_polynomial_principle)
    (hP : polynomial_extension_condition_13) (hE : field_base_change_condition_1 k F k' F') {P' : Place_1 k' F'} {P : Place_1 k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' P.exists_bounded_homogeneous_reduction) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := exists_ratio_of_linear_combinations hE b t
  have exc_101 : t ≠ 0 := by
    intro h0; rw [h0, Place_1.valuation_eq_exp_neg_order] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact exc_101 hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact exc_101 hφψ
  obtain ⟨m, -, -, h1, h_loc_21736⟩ := exists_common_valuation_order b hM hA hC h_mem_862 hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := exists_common_valuation_order b hM hA hC h_mem_862 hP h ψ hψ
  rw [hφψ, P'.ord_div hM h1 h2, h_loc_21736, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := uniformizer_valuation_property hM h_mem_862 hP h; omega) ht

end UniformSectionFrameBounds

private theorem place_extension_relation [IsCurveFunctionField k F] [IsCurveFunctionField k' F'] (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (h_mem_862 : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) (hE : field_base_change_condition_1 k F k' F')
    (P' : Place_1 k' F') (P : Place_1 k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f := by
  by_cases hf : f = 0
  · simp [hf, Place_1.valuation_eq_exp_neg_order]
  rw [valuation_map_eq_uniformizer hM h_mem_862 hP h hf, valuation_uniformizer_of_comap hM hA hC h_mem_862 hP hE h, one_mul]

private theorem places_over_same_place [IsCurveFunctionField k F] [IsCurveFunctionField k' F'] (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (h_mem_862 : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) (hE : field_base_change_condition_1 k F k' F')
    (P₁ P₂ : Place_1 k' F') (P : Place_1 k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply Place_1.function_ext
  ext y
  rw [h_mem_862 k' F' P₁ y, h_mem_862 k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, Place_1.finrank_le_sum_local_contributions]
  obtain ⟨φ, ψ, hφψ⟩ := exists_ratio_of_linear_combinations hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, h_arg_2279, h_arg_1315, h_arg_4251⟩ := exists_common_valuation_order b hM hA hC h_mem_862 hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', h_arg_1083, h_arg_12748⟩ := exists_common_valuation_order b hM hA hC h_mem_862 hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, h_arg_7561, -, h_arg_343⟩ := exists_common_valuation_order b hM hA hC h_mem_862 hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, h_arg_9518⟩ := exists_common_valuation_order b hM hA hC h_mem_862 hP h₂ ψ hψ
  have hm := valuation_exponent_unique ⟨hm₁, h_arg_2279⟩ ⟨hm₂, h_arg_7561⟩
  have hn := valuation_exponent_unique ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.valuation_pow_degree_le_of_total_degree_le y = m₁ - n₁ := by
    rw [hφψ, P₁.ord_div hM h_arg_1315 h_arg_1083, h_arg_4251, h_arg_12748, valuation_uniformizer_of_comap hM hA hC h_mem_862 hP hE h₁]; ring
  have o₂ : P₂.valuation_pow_degree_le_of_total_degree_le y = m₂ - n₂ := by
    rw [hφψ, P₂.ord_div hM h_arg_1315 h_arg_1083, h_arg_343, h_arg_9518, valuation_uniformizer_of_comap hM hA hC h_mem_862 hP hE h₂]; ring
  simp only [Place_1.finrank_le_sum_local_contributions, hy, false_or, o₁, o₂, hm, hn]

end ValuationRestriction_9

theorem intermediate_field_valuation_bound_29 : valuation_extension_condition_207 := by
  intro _ hM hA hC h_mem_862 hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (h_mem_862 k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : Place_1 k F :=
        { R := P'.R.comap (algebraMap F F')
          coefficient_map_eq := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.coefficient_map_eq _
          ne_top := htop }
      exact ⟨P, rfl, ValuationRestriction_9.place_extension_relation hM hA hC h_mem_862 hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := ValuationRestriction_9.exists_place_extension hM hC h_mem_862 hP hE P
    exact ⟨P', hP', fun Q hQ => ValuationRestriction_9.places_over_same_place hM hA hC h_mem_862 hP hE Q P' P hQ hP'⟩

end w_arith.IntermediateFieldIndependence_2
