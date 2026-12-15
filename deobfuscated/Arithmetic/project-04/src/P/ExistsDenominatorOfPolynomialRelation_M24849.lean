module
public import P.FramedConeData_M42305
public import P.PeriodCoefficientAlgebra_M81914
public import P.ExistsFactorialCoordinates_M62282
public import P.MemIndexLatticeIffClearDenominator_M37181

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1 TensorProduct

section h_arg_7628

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (localization_relation_of_weighted_sum_eq_zero K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (localization_relation_of_weighted_sum_eq_zero K h) := Subalgebra.algebra _
instance (h : B) : Algebra (localization_relation_of_weighted_sum_eq_zero K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (index_lattice B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (index_lattice B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (index_lattice B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (exists_chart_for_parameter_fiber B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (exists_chart_for_parameter_fiber B y c) := Subalgebra.algebra _

variable (B) in
def coordinate_tuple_condition_1 (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (exists_chart_for_parameter_fiber B y c)

end h_arg_7628

variable {g M : ℕ}



def period_specialization_1 (g : ℕ) : relative_polynomial g →+* period_scalar_algebra g := period_fraction_map g

theorem period_map_algebra_map (F : polynomial_index_space_1 g) :
    period_specialization_1 g (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F) = period_algebra_map g F := by
  change period_fraction_map g (algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) F) = _
  rw [period_fraction_map, IsFractionRing.lift_algebraMap]
  rfl

theorem period_map_complex_scalar (z : ℂ) :
    period_specialization_1 g (algebraMap ℂ (relative_polynomial g) z) = algebraMap ℂ (period_scalar_algebra g) z := by
  change period_specialization_1 g (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (algebraMap ℂ (polynomial_index_space_1 g) z)) = _
  rw [period_map_algebra_map, AlgHom.commutes]

def transport_derivation_1 {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def transport_coordinate_derivations {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : valuation_level_condition.ScaledCoordinateDerivations O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : valuation_level_condition.ScaledCoordinateDerivations O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => transport_derivation_1 e (F.part i)
      part_eq_delta := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.part_eq_delta]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem eigenvectors_sum_eq_zero_imp_zero {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v wed_100 hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, wed_100 m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => wed_100 m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := wed_100 a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have parabolic_automorphism_of_scale : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact parabolic_automorphism_of_scale (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem span_eq_top_of_base_change {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def PeriodCoefficientAlgebra.period_coefficients_index_lattice {c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (b : PeriodCoefficientAlgebra g M c B) :
    PeriodCoefficientAlgebra g M c (index_lattice B (period_scalar_algebra g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (mem_index_lattice_iff_clear_denominator B (period_scalar_algebra g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (polynomial_index_space_1 g)), ?_⟩
    have hn' : (n : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  is_unit_two_of_odd_char := by
    have h := b.is_unit_two_of_odd_char.map (algebraMap B (index_lattice B (period_scalar_algebra g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  polynomial_parameter_eq := b.polynomial_parameter_eq
  null a := algebraMap B _ (b.null a)
  local_polynomial_eq a := b.local_polynomial_eq a
  minor E := algebraMap B _ (b.minor E)
  matrix_strict_bound E := b.matrix_strict_bound E
  ideal_matrix_eq := by
    rw [show Set.range (fun E => algebraMap B (index_lattice B (period_scalar_algebra g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.ideal_matrix_eq, Ideal.map_top]
  polynomial_data_eq_1 s := by
    rw [show (fun a => algebraMap B (index_lattice B (period_scalar_algebra g)) (b.null a)) '' {a | rank_data_compatible a s} =
      algebraMap B _ '' (b.null '' {a | rank_data_compatible a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.polynomial_data_eq_1 s, Ideal.map_top]

namespace FramedConeData

variable (T : FramedConeData g M)

def period_cone_hom : T.cone.generated_field_subalgebra →+* period_scalar_algebra g :=
  Ideal.Quotient.lift T.cone.I ((period_fraction_map g).comp T.ρ) fun G hG => by
    rw [← T.evaluation_identity_1, RingHom.mem_ker] at hG
    exact (congrArg (period_fraction_map g) hG).trans (map_zero _)

instance : Algebra T.cone.generated_field_subalgebra (period_scalar_algebra g) := T.period_cone_hom.toAlgebra

theorem map_coordinate_eq_period_fraction (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk G) = period_fraction_map g (T.ρ G) := rfl

theorem polynomial_algebra_map_injective : Function.Injective (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : period_fraction_map g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (period_fraction_map g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.evaluation_identity_1 ▸ RingHom.mem_ker.2 hG)

theorem map_coordinate_eq_period_eval (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk G) = period_specialization_1 g (T.ρ G) := rfl

theorem coordinate_polynomial_mem_generated_field (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    period_specialization_1 g (T.ρ G) = algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk G) := rfl

theorem cone_coordinate_ne_zero (k : Fin T.r) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.polynomial_algebra_map_injective).2 fun h => T.polynomial_ne_zero_1 k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def exists_denominator_of_polynomial_relation (N : ℕ) (k : Fin T.r) : T.cone.generated_field_subalgebra := T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k)

theorem map_character_coordinate (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k) =
      (N : period_scalar_algebra g) * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) := by
  rw [exists_denominator_of_polynomial_relation, show T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k) = T.cone.coordinate_ring_quotient_mk (C (N : ℤ)) * T.cone.coordinate_ring_quotient_mk (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem denominator_ne_zero_1 {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.exists_denominator_of_polynomial_relation N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g)) h
  rw [map_character_coordinate, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.cone_coordinate_ne_zero k) h'

abbrev polynomial_level_index_type (N : ℕ) (k : Fin T.r) : Type := localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k)

abbrev level_coordinate_type (N : ℕ) (k : Fin T.r) : Type := index_lattice (T.polynomial_level_index_type N k) (period_scalar_algebra g)

theorem is_localization_away_denominator {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.exists_denominator_of_polynomial_relation N k) (T.polynomial_level_index_type N k) :=
  localization_away_of_kernel T.polynomial_algebra_map_injective (T.denominator_ne_zero_1 hN k)

def localized_cone_equiv {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.polynomial_aux_type (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.generated_field_subalgebra] T.polynomial_level_index_type N k :=
  haveI : IsLocalization.Away (T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k)) (T.polynomial_level_index_type N k) :=
    T.is_localization_away_denominator hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k))) _ _

theorem map_intermediate_algebra_map (N : ℕ) (k : Fin T.r) (x : T.cone.generated_field_subalgebra) :
    algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g) (algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) x) =
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) x := rfl

theorem polynomial_period_map_injective (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g)) := Subtype.val_injective

theorem is_unit_coordinate_polynomial {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (T.ch k))) := by
  have : IsLocalization.Away (T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k)) (T.polynomial_level_index_type N k) :=
    T.is_localization_away_denominator hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k))
  rw [show T.cone.coordinate_ring_quotient_mk (C (N : ℤ) * T.ch k) = T.cone.coordinate_ring_quotient_mk (C (N : ℤ)) * T.cone.coordinate_ring_quotient_mk (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem mem_period_fraction_map_range {N : ℕ} (k : Fin T.r) (b : T.polynomial_level_index_type N k) :
    algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g) b ∈ (period_fraction_map g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (period_fraction_map g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_cone_coordinates_2 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : PeriodCoefficientAlgebra g M T.c (T.polynomial_level_index_type N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.coordinate_ring_quotient_mk (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.is_localization_away_denominator hN k
  let null : Der_100 g M → T.polynomial_level_index_type N k :=
    fun a => algebraMap _ _ (T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm a))))
  have h_loc_13536 : ∀ a, algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g) (null a) = period_algebra_map g (theta_constant M a) := by
    intro a
    rw [map_intermediate_algebra_map, map_coordinate_eq_period_eval, T.map_X_inl, Equiv.apply_symm_apply, period_map_algebra_map]
  refine ⟨{
    injective := T.polynomial_period_map_injective N k
    mem_range := T.mem_period_fraction_map_range k
    is_unit_two_of_odd_char := ?_
    root := algebraMap _ _ (T.cone.coordinate_ring_quotient_mk T.root)
    polynomial_parameter_eq := ?_
    null := null
    local_polynomial_eq := h_loc_13536
    minor := fun E => algebraMap _ _ (T.cone.coordinate_ring_quotient_mk (T.D E))
    matrix_strict_bound := ?_
    ideal_matrix_eq := span_eq_top_of_base_change (T.localized_cone_equiv hN k) _ (T.span_range_deriv_eq_top_of_transcendence_basis N hN₀ k)
    polynomial_data_eq_1 := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.polynomial_level_index_type N k) (T.exists_denominator_of_polynomial_relation N k)
    have h2 : T.exists_denominator_of_polynomial_relation N k = 2 * T.cone.coordinate_ring_quotient_mk (C (m : ℤ) * T.ch k) := by
      rw [exists_denominator_of_polynomial_relation, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [map_intermediate_algebra_map, map_coordinate_eq_period_eval, T.map_root_1, period_map_complex_scalar]
  · intro E
    rw [map_intermediate_algebra_map, map_coordinate_eq_period_eval, T.map_matrix_element, map_mul, map_natCast, period_map_algebra_map]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.exists_integer_weights k
    have hch : algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (T.ch k)) =
        ∑ σ, (n σ : T.polynomial_level_index_type N k) * ∏ t, null (σ t) := by
      apply T.polynomial_period_map_injective N k
      rw [map_intermediate_algebra_map, map_coordinate_eq_period_eval, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, period_map_algebra_map, rank_reindex_matrix]
      simp only [h_loc_13536, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.is_unit_coordinate_polynomial hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have to_homogeneous_elimination_data := hn σ hσ
    let t : Der_100 g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : rank_data_compatible (σ t) s := fun j => ⟨(to_homogeneous_elimination_data t j).1, (to_homogeneous_elimination_data t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem nonempty_period_coefficient_algebra {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (PeriodCoefficientAlgebra g M T.c (T.level_coordinate_type N k)) :=
  ⟨(T.exists_cone_coordinates_2 hN h k).choose.period_coefficients_index_lattice⟩

theorem clear_period_character_denominator {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : period_scalar_algebra g} :
    x ∈ index_lattice (T.polynomial_level_index_type N k) (period_scalar_algebra g) ↔ ∃ (m : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M ∧
      x * period_fraction_map g (T.ρ (T.ch k)) ^ m = period_algebra_map g F := by
  have := T.is_localization_away_denominator hN k
  have hch := T.cone_coordinate_ne_zero k
  have hN' : (N : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M ∧
    x * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) ^ m = period_algebra_map g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (mem_index_lattice_iff_clear_denominator _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.exists_denominator_of_polynomial_relation N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g)) hr
    rw [map_mul, map_pow, map_intermediate_algebra_map, map_intermediate_algebra_map, map_character_coordinate] at hr'
    obtain ⟨m', F, hF, h_loc_23403⟩ := T.exists_mul_pow_mem_of_mem_minimal_prime G k
    have h_loc_20387 := congrArg (period_specialization_1 g) h_loc_23403
    rw [map_mul, map_pow, period_map_algebra_map, coordinate_polynomial_mem_generated_field, coordinate_polynomial_mem_generated_field] at h_loc_20387
    have hn' : (n : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k))) ^ j *
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) ^ m' * hb +
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) ^ m' * hr' + h_loc_20387
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.exists_polynomial_of_mem F hF
    have hG' : algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk G) = n * period_algebra_map g F := by
      rw [map_coordinate_eq_period_eval, hG, map_mul, map_natCast, period_map_algebra_map]
    have hn' : (n : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let fderiv_inv_apply_1 : T.polynomial_level_index_type N k :=
      ⟨(algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : period_scalar_algebra g)⁻¹ * algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g)
        (algebraMap _ _ (T.cone.coordinate_ring_quotient_mk G) * ((N : T.polynomial_level_index_type N k) * fderiv_inv_apply_1) ^ m) ∈
          index_lattice (T.polynomial_level_index_type N k) (period_scalar_algebra g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g) fderiv_inv_apply_1 =
        ((N : period_scalar_algebra g) * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k))⁻¹ = _
      rw [map_character_coordinate]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, map_intermediate_algebra_map, hG']
    have h_loc_24857 : (N : period_scalar_algebra g) * ((N : period_scalar_algebra g) *
        algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)))⁻¹ =
        (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)))⁻¹ := by
      field_simp
    rw [h_loc_24857, ← hx, inv_pow]
    field_simp

theorem coordinate_polynomial_span_eq_top {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (T.cone.W f))) = ⊤ :=
  span_eq_top_of_base_change (T.localized_cone_equiv hN k) _ (T.matrix_of_diagonal_off_range N h k)

theorem formally_smooth_of_dvd {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.polynomial_level_index_type N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.localized_cone_equiv hN k).restrictScalars ℤ)

theorem cone_coordinate_relation {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (valuation_level_condition.ScaledCoordinateDerivations ℤ
      (fun s => algebraMap _ (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm (T.frame_equiv f s))))))
      (algebraMap _ (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (T.cone.W f)))) :=
  ⟨transport_coordinate_derivations ((T.localized_cone_equiv hN k).restrictScalars ℤ) (T.univariate_coordinate_grading N h k f hf)
    (fun _ => (T.localized_cone_equiv hN k).commutes _) ((T.localized_cone_equiv hN k).commutes _)⟩

theorem weighted_homogeneous_substitution {σ : period_scalar_algebra g →+* period_scalar_algebra g}
    (hσ : ∀ (d : ℕ) (F : polynomial_index_space_1 g), period_degree_condition d F → σ (period_algebra_map g F) = 2 ^ d * period_algebra_map g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.weighted_norm_mul_le d) :
    σ (algebraMap _ (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk G)) = 2 ^ d * algebraMap _ (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.polynomial_degree_condition_124 G d hG
  have h1 := congrArg (period_specialization_1 g) hPQ
  rw [map_mul, period_map_algebra_map, period_map_algebra_map] at h1
  have hQ' : period_algebra_map g Q ≠ 0 := fun h0 => hQ (period_algebra_map_injective (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [map_coordinate_eq_period_eval]
  have h3 : (σ (period_specialization_1 g (T.ρ G)) - 2 ^ d * period_specialization_1 g (T.ρ G)) * (2 ^ e * period_algebra_map g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem period_scaling_identity {σ : period_scalar_algebra g →+* period_scalar_algebra g}
    (hσ : ∀ (d : ℕ) (F : polynomial_index_space_1 g), period_degree_condition d F → σ (period_algebra_map g F) = 2 ^ d * period_algebra_map g F)
    {d : ℕ} {r : T.cone.generated_field_subalgebra}
    (hr : σ (algebraMap _ (period_scalar_algebra g) r) = 2 ^ d * algebraMap _ (period_scalar_algebra g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.weighted_norm_mul_le d ∧ T.cone.coordinate_ring_quotient_mk G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.weighted_norm_mul_le G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.weighted_norm_mul_le m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.weighted_norm_mul_le G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.weighted_norm_mul_le d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.polynomial_algebra_map_injective ?_⟩
  let y : ℕ → period_scalar_algebra g := fun m =>
    algebraMap _ _ (T.cone.coordinate_ring_quotient_mk (weightedHomogeneousComponent T.cone.weighted_norm_mul_le m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.weighted_homogeneous_substitution hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have h_mem_842 : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := eigenvectors_sum_eq_zero_imp_zero σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with h_le_3771
      · subst h_le_3771
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, h_mem_842, ← hx])
    d h_mem_842
  simpa [sub_eq_zero] using h0

end FramedConeData

end w_arith.AbelianHeights_1
