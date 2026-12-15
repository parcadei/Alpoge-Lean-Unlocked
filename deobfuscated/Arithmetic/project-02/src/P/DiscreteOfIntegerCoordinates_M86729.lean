import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace absolute_value_condition_holds_2

theorem exists_filtered_section_pair {K K' : Type} [Field K] [Field K'] [Algebra K K'] {n : ℕ} {f : K} {w : K'}
    (hn : 0 < n) (h : local_expansion_condition n f w) : ∃ B : Basis (Fin n) K K', ∀ i, B i = w ^ (i : ℕ) := by
  have hint : IsIntegral K w := ⟨X ^ n - C f, monic_X_pow_sub_C f hn.ne', by simp [h.1]⟩
  let pb := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq h.2.1).trans IntermediateField.topEquiv)
  have hgen : pb.gen = w := by simp [pb]
  have hdim : pb.dim = n := by rw [← pb.finrank, h.2.2]
  exact ⟨pb.basis.reindex (finCongr hdim), fun i => by simp [hgen]⟩

theorem finrank_adjoin_tower {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K]
    [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (x : K) :
    finrank k⟮algebraMap K K' x⟯ K' = finrank k⟮x⟯ K * finrank K K' := by
  have is_unit_of_matrix_base_change : (k⟮x⟯).map (IsScalarTower.toAlgHom k K K') = k⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  exact (Algebra.finrank_eq_of_equiv_equiv
    (((k⟮x⟯).equivMap (IsScalarTower.toAlgHom k K K')).trans
      (IntermediateField.equivOfEq is_unit_of_matrix_base_change)).toRingEquiv
    (RingEquiv.refl K') (by ext; rfl)).symm

theorem aeval_eq_aeval_monic_remainder {R F F' : Type} [CommRing R] [Field F] [Field F'] [Algebra F F']
    (f : R) {n : ℕ} (σ : R →+* F) (z : F') (hz : z ^ n = algebraMap F F' (σ f))
    (p : R[X]) : aeval z (p.map σ) = aeval z ((p %ₘ (X ^ n - C f)).map σ) := by
  conv_lhs => rw [← modByMonic_add_div p (X ^ n - C f)]
  simp [Polynomial.map_add, Polynomial.map_mul, hz]

theorem nat_degree_map_remainder_lt {R F : Type} [CommRing R] [Nontrivial R] [Field F] (f : R)
    {n : ℕ} (hn : 0 < n) (σ : R →+* F) (p : R[X]) :
    ((p %ₘ (X ^ n - C f)).map σ).natDegree < n := by
  refine lt_of_le_of_lt natDegree_map_le ?_
  by_cases hr : p %ₘ (X ^ n - C f) = 0
  · simp [hr, hn]
  · rw [natDegree_lt_iff_degree_lt hr]
    simpa [degree_X_pow_sub_C hn] using degree_modByMonic_lt p (monic_X_pow_sub_C f hn.ne')

theorem aeval_eq_sum_coeff_smul_basis {F F' : Type} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (B : Basis (Fin n) F F') {z : F'} (hB : ∀ i, B i = z ^ (i : ℕ)) (P : F[X])
    (hP : P.natDegree < n) : aeval z P = ∑ i : Fin n, P.coeff i • B i := by
  rw [aeval_eq_sum_range' hP, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • z ^ i)]
  simp [hB]

theorem repr_aeval_eq_coeff {F F' : Type} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (B : Basis (Fin n) F F') {z : F'} (hB : ∀ i, B i = z ^ (i : ℕ)) (P : F[X])
    (hP : P.natDegree < n) (i : Fin n) : B.repr (aeval z P) i = P.coeff i := by
  rw [aeval_eq_sum_coeff_smul_basis B hB P hP, B.repr_sum_self]

section lattice

variable {K K' L L' : Type} [Field K] [Field K'] [Algebra K K'] [Field L] [Field L'] [Algebra L L']
  {n : ℕ} (V : ValuationSubring K) (B : Basis (Fin n) K K')

def dis_101 : Set K' := {x | ∀ i, B.repr x i ∈ V}

theorem repr_algebra_map_eq_const_coeff (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) (d : K) (i : Fin n) :
    B.repr (algebraMap K K' d) i = (C d).coeff i := by
  simpa using repr_aeval_eq_coeff B hB (C d) (by simpa using hn) i

theorem algebra_map_mem_discrete_iff (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) (d : K) :
    algebraMap K K' d ∈ dis_101 V B ↔ d ∈ V := by
  constructor
  · intro h
    simpa [repr_algebra_map_eq_const_coeff B hn hB] using h ⟨0, hn⟩
  · intro hd i
    rw [repr_algebra_map_eq_const_coeff B hn hB, coeff_C]
    split_ifs
    exacts [hd, V.zero_mem]

theorem repr_aeval_eq_remainder_coeff (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (p : V[X]) (i : Fin n) :
    B.repr (aeval w (p.map (algebraMap V K))) i = ((p %ₘ (X ^ n - C f)).coeff i : K) := by
  rw [aeval_eq_aeval_monic_remainder f (algebraMap V K) w hw p,
    repr_aeval_eq_coeff B hB _ (nat_degree_map_remainder_lt f hn _ p), coeff_map]
  rfl

theorem aeval_mem_power_basis_lattice (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (p : V[X]) : aeval w (p.map (algebraMap V K)) ∈ dis_101 V B :=
  fun i => by
    rw [repr_aeval_eq_remainder_coeff V B f hn hB hw p i]
    exact SetLike.coe_mem _

theorem exists_integral_polynomial_representation {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) {x : K'}
    (hx : x ∈ dis_101 V B) : ∃ p : V[X], aeval w (p.map (algebraMap V K)) = x := by
  refine ⟨∑ i : Fin n, C (⟨B.repr x i, hx i⟩ : V) * X ^ (i : ℕ), ?_⟩
  conv_rhs => rw [← B.sum_repr x]
  simp [Polynomial.map_sum, hB, Algebra.smul_def]

theorem integer_coordinates_mul (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) {x y : K'} (hx : x ∈ dis_101 V B) (hy : y ∈ dis_101 V B) :
    x * y ∈ dis_101 V B := by
  obtain ⟨p, rfl⟩ := exists_integral_polynomial_representation V B hB hx
  obtain ⟨q, rfl⟩ := exists_integral_polynomial_representation V B hB hy
  rw [← map_mul, ← Polynomial.map_mul]
  exact aeval_mem_power_basis_lattice V B f hn hB hw _

variable (ρ : V →+* L) (B' : Basis (Fin n) L L')

def reduce (x : K') (hx : x ∈ dis_101 V B) : L' := ∑ i, ρ ⟨B.repr x i, hx i⟩ • B' i

theorem polynomial_specialization_compatibility (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (p : V[X]) {x : K'} (hx : x ∈ dis_101 V B)
    (he : aeval w (p.map (algebraMap V K)) = x) : reduce V B ρ B' x hx = aeval w' (p.map ρ) := by
  subst he
  have hc : ∀ i, (⟨B.repr (aeval w (p.map (algebraMap V K))) i, hx i⟩ : V) =
      (p %ₘ (X ^ n - C f)).coeff i := fun i => Subtype.ext (repr_aeval_eq_remainder_coeff V B f hn hB hw p i)
  simp only [reduce, hc]
  rw [aeval_eq_aeval_monic_remainder f ρ w' hw' p,
    aeval_eq_sum_coeff_smul_basis B' hB' _ (nat_degree_map_remainder_lt f hn ρ p)]
  simp [coeff_map]

theorem integer_coordinate_valuation_bound (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) {x y : K'} (hx : x ∈ dis_101 V B)
    (hy : y ∈ dis_101 V B) (hxy : x * y ∈ dis_101 V B) :
    reduce V B ρ B' (x * y) hxy = reduce V B ρ B' x hx * reduce V B ρ B' y hy := by
  obtain ⟨p, hp⟩ := exists_integral_polynomial_representation V B hB hx
  obtain ⟨q, hq⟩ := exists_integral_polynomial_representation V B hB hy
  rw [polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' p hx hp, polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' q hy hq,
    polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' (p * q) hxy (by simp [hp, hq])]
  simp

theorem extension_power_compatibility (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) {x y : K'} (hx : x ∈ dis_101 V B)
    (hy : y ∈ dis_101 V B) (hxy : x + y ∈ dis_101 V B) :
    reduce V B ρ B' (x + y) hxy = reduce V B ρ B' x hx + reduce V B ρ B' y hy := by
  obtain ⟨p, hp⟩ := exists_integral_polynomial_representation V B hB hx
  obtain ⟨q, hq⟩ := exists_integral_polynomial_representation V B hB hy
  rw [polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' p hx hp, polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' q hy hq,
    polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' (p + q) hxy (by simp [hp, hq])]
  simp

theorem root_extension_valuation_comparison (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (d : K) (hd : d ∈ V)
    (h : algebraMap K K' d ∈ dis_101 V B) :
    reduce V B ρ B' (algebraMap K K' d) h = algebraMap L L' (ρ ⟨d, hd⟩) := by
  rw [polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' (C ⟨d, hd⟩) h (by simp)]
  simp

theorem reduce_ne_zero_of_repr_one {u : K'} (hu : u ∈ dis_101 V B) (i₀ : Fin n) (h1 : B.repr u i₀ = 1) :
    reduce V B ρ B' u hu ≠ 0 := by
  intro h0
  have h2 := congrArg (fun y => B'.repr y i₀) h0
  simp only [reduce, B'.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  have h3 : (⟨B.repr u i₀, hu i₀⟩ : V) = 1 := Subtype.ext h1
  rw [h3, map_one] at h2
  exact one_ne_zero h2

theorem exists_primitive_polynomial_presentation (hn : 0 < n) {x : K'} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ (u : K') (hu : u ∈ dis_101 V B), x = algebraMap K K' c * u ∧
      reduce V B ρ B' u hu ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.valuation (B.repr x i)) Finset.univ_nonempty
  have hc : B.repr x i₀ ≠ 0 := by
    intro hc0
    apply hx
    have hz : ∀ i, B.repr x i = 0 := fun i => by
      have h := hi₀ i (Finset.mem_univ _)
      rw [hc0, map_zero] at h
      exact (Valuation.zero_iff _).mp (le_antisymm h zero_le)
    rw [← B.sum_repr x]
    simp [hz]
  have wed_100 : V.valuation (B.repr x i₀) ≠ 0 := by simpa using hc
  have h_loc_10914 : ∀ i, B.repr (algebraMap K K' (B.repr x i₀)⁻¹ * x) i =
      (B.repr x i₀)⁻¹ * B.repr x i := fun i => by
    rw [← Algebra.smul_def, map_smul]
    rfl
  have hmem : algebraMap K K' (B.repr x i₀)⁻¹ * x ∈ dis_101 V B := fun i => by
    rw [h_loc_10914, ← V.valuation_le_one_iff, map_mul, map_inv₀]
    calc (V.valuation (B.repr x i₀))⁻¹ * V.valuation (B.repr x i)
        ≤ (V.valuation (B.repr x i₀))⁻¹ * V.valuation (B.repr x i₀) := by
          gcongr
          exact hi₀ i (Finset.mem_univ _)
      _ = 1 := inv_mul_cancel₀ wed_100
  refine ⟨B.repr x i₀, hc, _, hmem, ?_, reduce_ne_zero_of_repr_one V B ρ B' hmem i₀ ?_⟩
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  · rw [h_loc_10914, inv_mul_cancel₀ hc]

theorem inv_mem_of_residue_ne_zero_2 (hρ : Function.Surjective ρ) {d : K} (hd : d ∈ V)
    (h : ρ ⟨d, hd⟩ ≠ 0) : d⁻¹ ∈ V := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hunit : IsUnit (⟨d, hd⟩ : V) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hmax]
    simpa [RingHom.mem_ker] using h
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  have h_lt_573 : d * (z : K) = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right h_lt_573]
  exact z.2

theorem power_basis_reduction_of_integral_element (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) {u : K'}
    (hu : u ∈ dis_101 V B) (hr : reduce V B ρ B' u hu ≠ 0) : u⁻¹ ∈ dis_101 V B := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hr
    have h0 : ∀ h : (0 : K) ∈ V, (⟨0, h⟩ : V) = 0 := fun _ => rfl
    simp [reduce, h0]
  obtain ⟨c, hc, v, wed_100, hinv, hrv⟩ := exists_primitive_polynomial_presentation V B ρ B' hn (inv_ne_zero hu0)
  have huv : u * v = algebraMap K K' c⁻¹ := by
    have hc' : algebraMap K K' c ≠ 0 := by simpa using hc
    rw [map_inv₀]
    field_simp
    calc u * v * algebraMap K K' c = u * (algebraMap K K' c * v) := by ring
      _ = 1 := by rw [← hinv, mul_inv_cancel₀ hu0]
  have hmul := integer_coordinates_mul V B f hn hB hw hu wed_100
  have h_loc_10644 : reduce V B ρ B' (u * v) hmul ≠ 0 := by
    rw [integer_coordinate_valuation_bound V B ρ B' f hn hB hB' hw hw' hu wed_100 hmul]
    exact mul_ne_zero hr hrv
  have hd : c⁻¹ ∈ V := (algebra_map_mem_discrete_iff V B hn hB _).1 (huv ▸ hmul)
  have h_mem_256 : c ∈ V := by
    have h := inv_mem_of_residue_ne_zero_2 V ρ hρ hd ?_
    · simpa using h
    · intro h0
      apply h_loc_10644
      have e : reduce V B ρ B' (u * v) hmul = reduce V B ρ B' (algebraMap K K' c⁻¹)
          ((algebra_map_mem_discrete_iff V B hn hB _).2 hd) := by
        congr 1
      rw [e, root_extension_valuation_comparison V B ρ B' f hn hB hB' hw hw' _ hd, h0, map_zero]
  rw [hinv]
  exact integer_coordinates_mul V B f hn hB hw ((algebra_map_mem_discrete_iff V B hn hB c).2 h_mem_256) wed_100

theorem power_basis_valuation_membership (f : V) (hn : 0 < n) {w : K'} {w' : L'}
    (hB : ∀ i, B i = w ^ (i : ℕ)) (hB' : ∀ i, B' i = w' ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (hw' : w' ^ n = algebraMap L L' (ρ f))
    (hρ : Function.Surjective ρ) (x : K') : x ∈ dis_101 V B ∨ x⁻¹ ∈ dis_101 V B := by
  by_cases hx : x = 0
  · left
    intro i
    simp [hx]
  obtain ⟨c, hc, u, hu, rfl, hr⟩ := exists_primitive_polynomial_presentation V B ρ B' hn hx
  rcases V.mem_or_inv_mem c with h | h
  · exact Or.inl (integer_coordinates_mul V B f hn hB hw ((algebra_map_mem_discrete_iff V B hn hB c).2 h) hu)
  · right
    rw [mul_inv, ← map_inv₀]
    exact integer_coordinates_mul V B f hn hB hw ((algebra_map_mem_discrete_iff V B hn hB _).2 h)
      (power_basis_reduction_of_integral_element V B ρ B' f hn hB hB' hw hw' hρ hu hr)

theorem reduction_surjective (hρ : Function.Surjective ρ) (y : L') :
    ∃ (x : K') (hx : x ∈ dis_101 V B), reduce V B ρ B' x hx = y := by
  choose a ha using fun i => hρ (B'.repr y i)
  refine ⟨∑ i, (a i : K) • B i, fun i => ?_, ?_⟩
  · rw [B.repr_sum_self]
    exact (a i).2
  · have h : ∀ i (h : B.repr (∑ j, (a j : K) • B j) i ∈ V),
        (⟨B.repr (∑ j, (a j : K) • B j) i, h⟩ : V) = a i :=
      fun i h => Subtype.ext (by
        show B.repr (∑ j, (a j : K) • B j) i = a i
        rw [B.repr_sum_self])
    simp only [reduce, h, ha]
    exact B'.sum_repr y

def transported_valuation_subring (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) : ValuationSubring K' where
  carrier := dis_101 V B
  mul_mem' hx hy := integer_coordinates_mul V B f hn hB hw hx hy
  one_mem' := by
    rw [← map_one (algebraMap K K')]
    exact (algebra_map_mem_discrete_iff V B hn hB 1).2 (one_mem V)
  add_mem' hx hy i := by simpa using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa using neg_mem (hx i)
  mem_or_inv_mem' := power_basis_valuation_membership V B ρ B' f hn hB hB' hw hw' hρ

def power_basis_valuation_extension (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) :
    transported_valuation_subring V B ρ B' f hn hB hB' hw hw' hρ →+* L' where
  toFun x := reduce V B ρ B' x.1 x.2
  map_one' := by
    exact (polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' 1 _ (by simp)).trans (by simp)
  map_mul' x y := integer_coordinate_valuation_bound V B ρ B' f hn hB hB' hw hw' x.2 y.2 (x * y).2
  map_zero' := by
    exact (polynomial_specialization_compatibility V B ρ B' f hn hB hB' hw hw' 0 _ (by simp)).trans (by simp)
  map_add' x y := extension_power_compatibility V B ρ B' f hn hB hB' hw hw' x.2 y.2 (x + y).2

end lattice

end absolute_value_condition_holds_2

theorem absolute_value_condition_holds_2 : abs_growth_of_compatible_specialization := by
  intro k K K' _ _ _ _ _ _ _ κ L L' _ _ _ _ _ _ _ v V ρ φ f g n w w' hn h_loc_10644 hw hw' hgen
  obtain ⟨B, hB⟩ := absolute_value_condition_holds_2.exists_filtered_section_pair hn hw
  obtain ⟨B', hB'⟩ := absolute_value_condition_holds_2.exists_filtered_section_pair hn hw'
  obtain ⟨wed_100, hρ, hconst, hφ, hfin⟩ := h_loc_10644
  let V' := absolute_value_condition_holds_2.transported_valuation_subring V B ρ B' f hn hB hB' hw.1 hw'.1 hρ
  let ρ' := absolute_value_condition_holds_2.power_basis_valuation_extension V B ρ B' f hn hB hB' hw.1 hw'.1 hρ
  have hmem : ∀ d : K, algebraMap K K' d ∈ V' ↔ d ∈ V :=
    absolute_value_condition_holds_2.algebra_map_mem_discrete_iff V B hn hB
  have h_loc_10644 : ∀ (d : K) (hd : d ∈ V),
      ρ' ⟨algebraMap K K' d, (hmem d).2 hd⟩ = algebraMap L L' (ρ ⟨d, hd⟩) :=
    fun d hd => absolute_value_condition_holds_2.root_extension_valuation_comparison V B ρ B' f hn hB hB' hw.1 hw'.1 d hd _
  refine ⟨V', κ, L', inferInstance, inferInstance, inferInstance, ρ',
    ⟨algebraMap K K' φ.1, (hmem _).2 φ.2⟩, ?_, ?_, ?_, hgen, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply k K K', hmem, wed_100]
  · intro y
    obtain ⟨x, hx, hxy⟩ := absolute_value_condition_holds_2.reduction_surjective V B ρ B' hρ y
    exact ⟨⟨x, hx⟩, hxy⟩
  · ext y
    simp only [SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      have hd : algebraMap k K a ∈ V := by
        rw [← hmem, ← IsScalarTower.algebraMap_apply, ha]
        exact x.2
      have hx : x = ⟨algebraMap K K' (algebraMap k K a), (hmem _).2 hd⟩ :=
        Subtype.ext (by
          show x.1 = algebraMap K K' (algebraMap k K a)
          rw [← ha]
          exact IsScalarTower.algebraMap_apply k K K' a)
      have hS : ρ ⟨_, hd⟩ ∈ ρ '' {f | f.1 ∈ (algebraMap k K).range} := ⟨⟨_, hd⟩, ⟨a, rfl⟩, rfl⟩
      rw [hconst] at hS
      obtain ⟨c, hc⟩ := hS
      refine ⟨c, ?_⟩
      rw [hx, h_loc_10644 _ hd, ← hc, ← IsScalarTower.algebraMap_apply]
    · rintro ⟨c, rfl⟩
      have hS : algebraMap κ L c ∈ ρ '' {f | f.1 ∈ (algebraMap k K).range} := by
        rw [hconst]
        exact ⟨c, rfl⟩
      obtain ⟨z, ⟨a, ha⟩, hz⟩ := hS
      refine ⟨⟨algebraMap K K' z.1, (hmem _).2 z.2⟩, ⟨a, ?_⟩, ?_⟩
      · rw [IsScalarTower.algebraMap_apply k K K', ha]
      · have hz' : ρ ⟨z.1, z.2⟩ = algebraMap κ L c := hz
        rw [h_loc_10644 z.1 z.2, hz', ← IsScalarTower.algebraMap_apply]
  · rintro ⟨c, hc⟩
    apply hφ
    refine ⟨c, (algebraMap L L').injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hc]
    exact h_loc_10644 φ.1 φ.2
  · have hφ' : ρ' ⟨algebraMap K K' φ.1, (hmem _).2 φ.2⟩ = algebraMap L L' (ρ φ) := h_loc_10644 φ.1 φ.2
    rw [hφ', absolute_value_condition_holds_2.finrank_adjoin_tower, absolute_value_condition_holds_2.finrank_adjoin_tower,
      hfin, hw.2.2, hw'.2.2]

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
