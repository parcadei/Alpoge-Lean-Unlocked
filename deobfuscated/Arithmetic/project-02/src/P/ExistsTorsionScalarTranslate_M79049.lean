import P.MapAbelianVarietyPointsInjective_M36826

section

section
open Module
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

private theorem geom_sum_double {R : Type} [Ring R] (T : R) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), T ^ i = (1 + T) * ∑ i ∈ Finset.range k, (T ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      mul_add, ← pow_mul, add_mul 1 T (T ^ _), one_mul, pow_succ' T (2 * k), add_assoc]

private theorem geom_sum_mod_two {R : Type} [Ring R] (S : R) (k : ℕ) :
    ∃ U V : R, ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = k + 2 * U ∧ (1 + 4 * S) ^ k = 1 + 2 * V := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨U, V, a, b⟩ := ih
    refine ⟨U + V, V + 2 * S + 4 * (V * S), ?_, ?_⟩
    · rw [Finset.sum_range_succ, a, b]
      push_cast
      noncomm_ring
    · rw [pow_succ, b]
      noncomm_ring

theorem exists_two_adic_geometric_factor {R : Type} [Ring R] {k : ℕ} (com_109 : k ≠ 0) :
    ∃ v : ℕ, ∀ S : R, ∃ U : R,
    ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = 2 ^ v • (1 + 2 * U) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨v, h⟩ := ih m (by omega) (by omega)
      refine ⟨v + 1, fun S => ?_⟩
      obtain ⟨U, e⟩ := h (2 * S + 4 * (S * S))
      refine ⟨S + U + 2 * (S * U), ?_⟩
      rw [geom_sum_double, show (1 + 4 * S) ^ 2 = 1 + 4 * (2 * S + 4 * (S * S)) by noncomm_ring, e,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      noncomm_ring
    · refine ⟨0, fun S => ?_⟩
      obtain ⟨U, -, a, -⟩ := geom_sum_mod_two S (2 * m + 1)
      refine ⟨m + U, ?_⟩
      rw [a, pow_zero, one_smul]
      push_cast
      noncomm_ring

theorem orbit_eq_of_congruences {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (B : ℕ →
    Λ) {k : ℕ} (com_109 : k ≠ 0)
    (h : B k = B 0) (T : ∀ j : ℕ, ∃ S : Λ →+ Λ, ∀ i < k, ∃ z,
      B (i + 1) = B i + 4 • S (B i) + 2 ^ j • z) :
    B 1 = B 0 := by
  obtain ⟨v, wed_100⟩ := exists_two_adic_geometric_factor (R := Module.End ℤ Λ) com_109
  have c {a b : Λ} {m : ℕ} (e : 2 ^ m • a = 2 ^ m • b) : a = b :=
    smul_right_injective Λ (pow_ne_zero m (two_ne_zero' ℤ)) (by
      simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using e)
  have exists_monic_division_degree_bound (U : Module.End ℤ Λ) (m : ℕ) :
    ∀ D z : Λ, D + 2 • U D = 2 ^ m • z → ∃ w, D = 2 ^ m • w := by
    induction m with
    | zero => exact fun D _ _ => ⟨D, by simp⟩
    | succ m ih =>
      intro D z e
      obtain ⟨D', rfl⟩ : ∃ D', D = 2 • D' :=
        ⟨2 ^ m • z - U D, by rw [smul_sub, ← mul_smul, ← pow_succ', ← e, add_sub_cancel_right]⟩
      obtain ⟨w, rfl⟩ := ih D' z (c (m := 1) (by
        rw [pow_one, smul_add, ← mul_smul 2 (2 ^ m), ← pow_succ', ← e, map_nsmul]))
      exact ⟨w, by rw [← mul_smul, ← pow_succ']⟩
  have key (m : ℕ) : ∃ w, B 1 - B 0 = 2 ^ m • w := by
    obtain ⟨S, hS⟩ := T (v + m)
    obtain ⟨U, hU⟩ := wed_100 S.toIntLinearMap
    set A : Module.End ℤ Λ := 1 + 4 * S.toIntLinearMap with hA
    have a (x) : A x = x + 4 • S x := by simp [hA]
    have d (i) (l : i < k) : ∃ z, B (i + 1) - B i = (A ^ i) (B 1 - B 0) + 2 ^ (v + m) • z := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨z, e⟩ := ih (by omega)
        obtain ⟨x, ex⟩ := hS i (by omega)
        obtain ⟨y, specialize_coefficients⟩ := hS (i + 1) l
        rw [← a] at ex specialize_coefficients
        refine ⟨A z + y - x, ?_⟩
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_add, ← map_nsmul, add_sub, ← add_assoc,
          ← map_add, ← e, map_sub, specialize_coefficients]
        nth_rw 2 [ex]
        abel
    choose! z hz using d
    have s := Finset.sum_range_sub B k
    rw [Finset.sum_congr rfl fun i l => hz i (Finset.mem_range.1 l), Finset.sum_add_distrib,
      ← LinearMap.sum_apply, hU, ← Finset.smul_sum, h, sub_self, pow_add, mul_smul] at s
    refine exists_monic_division_degree_bound U m _ (-∑ i ∈ Finset.range k, z i) (c (m := v) ?_)
    rw [smul_neg, smul_neg, eq_neg_iff_add_eq_zero, ← s, LinearMap.smul_apply]
    simp
  let b := Free.chooseBasis ℤ Λ
  refine sub_eq_zero.1 (b.ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨w, e⟩ := key (b.repr (B 1 - B 0) i).natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 2 ^ (b.repr (B 1 - B 0) i).natAbs)
    ⟨b.repr w i, ?_⟩ ?_
  · conv_lhs => rw [e]
    simp
  · rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {V B C G ι : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C]

theorem exists_equivariant_lattice_map_1 [Monoid G] (w : G →* AddMonoid.End C) (ρ : ι →
    V →+ C) (Λ : AddSubgroup V)
    (k : ∀ a, (∀ i, ρ i a = 0) → a ∈ Λ) (t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a')
    (s : ∀ γ, ∀ a ∈ Λ, ∃ a' ∈ Λ, ∀ i, w γ (ρ i a) = ρ i a') :
    ∃ Φ : G →* AddMonoid.End (V ⧸ Λ), ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → Φ γ a = a' := by
  have q : ∀ a b : V, (∀ i, ρ i a = ρ i b) → (a : V ⧸ Λ) = b := fun a b h =>
    QuotientAddGroup.eq_iff_sub_mem.2 (k _ fun i => by rw [map_sub, h, sub_self])
  choose F hF using t
  let f : G → V →+ V ⧸ Λ := fun γ => AddMonoidHom.mk' (fun a => (F γ a : V ⧸ Λ)) fun a b =>
    (q _ (F γ a + F γ b) fun i => by simp only [map_add, ← hF]).trans (QuotientAddGroup.mk_add ..)
  let φ : G → AddMonoid.End (V ⧸ Λ) := fun γ => QuotientAddGroup.lift Λ (f γ) fun a ha => by
    obtain ⟨a', m, e⟩ := s γ a ha
    exact (q (F γ a) a' fun i => by rw [← hF, e]).trans ((QuotientAddGroup.eq_zero_iff _).2 m)
  have h : ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → φ γ a = a' := fun γ a a' e =>
    q (F γ a) a' fun i => by rw [← hF, e]
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun γ γ' => AddMonoidHom.ext fun y => ?_⟩, h⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact h 1 a a fun i => by rw [map_one]; rfl
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    change φ (γ * γ') a = φ γ (φ γ' a)
    rw [h γ' a _ (hF γ' a), h γ _ _ (hF γ _)]
    exact h _ _ _ fun i => by rw [← hF, ← hF, map_mul]; rfl

theorem eq_zero_of_odd_and_two_power_torsion {c j : ℕ} (hc : c.Coprime 2) {x : C} (p : c • x = 0)
    (q : 2 ^ j • x = 0) : x = 0 := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right j)
  rw [← one_smul ℤ x, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, p, q]
  simp

theorem map_two_power_torsion_eq_zero (π : V →+ B) (D : B →+ C) {n c k : ℕ} (hc : c.Coprime 2)
    (d : n ∣ c * 2 ^ k)
    (v : ∀ a : V, ∃ b, a = 2 ^ k • b) (h : ∀ (j : ℕ) a, 2 ^ j • π a = 0 → n • D (π a) = 0) (j : ℕ)
    (a : V) (p : 2 ^ j • π a = 0) : D (π a) = 0 := by
  obtain ⟨b, rfl⟩ := v a
  obtain ⟨d, e⟩ := d
  refine eq_zero_of_odd_and_two_power_torsion (j := j) hc ?_ (by rw [← map_nsmul, p, map_zero])
  rw [map_nsmul, map_nsmul, smul_smul, e, mul_comm, mul_smul, h (j + k) b (by
    rw [pow_add, mul_smul, ← map_nsmul π (2 ^ k), p]), smul_zero]

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

section
open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
  {e : rational_alg_closure →+* ℂ} {ε : ℚ → rational_alg_closure} {g l : ℕ} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ}

theorem exists_normal_subgroup_index_le {G C : Type} [Group G] [AddCommGroup C]
    (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne',
    k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q =>
        Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

end

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open Filter Topology CategoryTheory AlgebraicGeometry ExplicitBounds_1.AbelianVariety_1.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : padic_galois_group} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {A : ProperIntegralVariety F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure PointedSectionMap (u : E → variety_base_change A σ) : Prop where
  zero : u 0 = 0
  integral_of_derivation_valuation_bounds : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).point_morphism ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z =>
      sectionValue_1 (u z).point_morphism V s) 0

theorem pointed_section_of_abelian_exponential {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ variety_base_change A σ}
    (h : AbelianExponentialMap t u) : PointedSectionMap u :=
  ⟨u.map_zero, fun W s hs => have := (h.integral_of_derivation_valuation_bounds W s).1.mem_nhds hs
    ⟨this, (h.integral_of_derivation_valuation_bounds W s).2.differentiableAt this⟩⟩

theorem PointedSectionMap.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E →
    variety_base_change A σ}
    (h : PointedSectionMap u) (L : E' →L[ℂ] E) : PointedSectionMap fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.integral_of_derivation_valuation_bounds W s hs).1,
      DifferentiableAt.comp (g := fun z => sectionValue_1 (u z).point_morphism W s) 0
        (L.map_zero ▸ (h.integral_of_derivation_valuation_bounds W s hs).2)
        L.differentiableAt⟩⟩

section
variable (C : EtaleCoordinateChart A n)

noncomputable def EtaleCoordinateChart.exists_torsion_scalar_translate (l : Fin n) : C.S :=
  algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def EtaleCoordinateChart.chart_coordinate_section (l : Fin n) : Γ(A.X.left, C.U) :=
  (C.sec (C.exists_torsion_scalar_translate l)).choose

theorem EtaleCoordinateChart.section_value_chart_coordinate_spec_map {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    sectionValue_1 (Affine.spec_map_1 w ≫ Complex.underlying_spec_morphism C.θ) C.U (C.chart_coordinate_section l) = w
      (C.exists_torsion_scalar_translate l) :=
  ((section_value_base_change_1 C.le w).2 _).trans (congrArg w (C.sec (C.exists_torsion_scalar_translate l)).choose_spec)

theorem EtaleCoordinateChart.gauge_eq_exp_sq_dist {R : Type} [CommRing R] [Algebra F R] :
    (1 : Complex.specOver_1 F R ⟶ A.X) = Complex.spec_over_map ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [Complex.spec_over_map_comp, Category.assoc, ← C.one, MonObj.comp_one]

theorem EtaleCoordinateChart.point_morphism_factorization (σ : F →+* ℂ) :
    (0 : variety_base_change A σ).point_morphism = Affine.spec_map_1 (σ.comp C.o.toRingHom) ≫ Complex.underlying_spec_morphism
    C.θ :=
  letI := σ.toAlgebra
  congrArg Complex.underlying_spec_morphism C.gauge_eq_exp_sq_dist

theorem EtaleCoordinateChart.zero_point_preimage_top_iff :
    ⊤ ≤ (0 : variety_base_change A σ).point_morphism ⁻¹ᵁ V ↔
    ⊤ ≤ (Affine.spec_map_1 C.o.toRingHom ≫ Complex.underlying_spec_morphism C.θ) ⁻¹ᵁ V := by
  rw [C.point_morphism_factorization]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := exists_principal_open_neighborhood _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [Affine.spec_map_comp_3, Category.assoc] using (section_value_base_change_1 h σ).1

theorem EtaleCoordinateChart.exists_common_number_field {u : E → variety_base_change A σ} (h : PointedSectionMap u) :
    ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0,
      (u x).point_morphism = Affine.spec_map_1 (Z x) ≫ Complex.underlying_spec_morphism C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).point_morphism ⁻¹ᵁ C.U →
        (u x).point_morphism = Affine.spec_map_1 w ≫ Complex.underlying_spec_morphism C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).point_morphism ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ :=
        Affine.exists_spec_map_factorization (Complex.underlying_spec_morphism C.θ) (u x).point_morphism (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := Complex.exists_alg_hom_of_spec C.θ (P := (u x).point_morphism_1) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).point_morphism ⁻¹ᵁ C.U :=
    h.zero ▸ C.point_morphism_factorization σ ▸ (section_value_base_change_1 C.le _).1
  have h3 := (h.integral_of_derivation_valuation_bounds _ 0 h0).1.mono h2
  refine ⟨Z, Affine.spec_map_comp_injective (Complex.underlying_spec_morphism C.θ)
    ((h2 0 h0).symm.trans (h.zero ▸ C.point_morphism_factorization σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.integral_of_derivation_valuation_bounds _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (section_value_base_change_1 C.le _).2])

theorem EtaleCoordinateChart.det_fderiv_quotient {I : Type} [Fintype I]
    (h0 : ⊤ ≤ (Affine.spec_map_1 C.o.toRingHom ≫ Complex.underlying_spec_morphism C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → variety_base_change A σ), PointedSectionMap u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => sectionValue_1 (u z).point_morphism C.U (C.chart_coordinate_section l)) L 0 ∧
        HasFDerivAt (fun z i => sectionValue_1 (u z).point_morphism V (t i)) M 0 ∧ ∀ v,
          M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => exists_uniform_section_coefficients_1 (fun a =>
    section_specialization_algebra_map (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := C.exists_common_number_field h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((determinant_product_equations_of_fintype (C.exists_torsion_scalar_translate l)).hasFDerivAt).congr_of_eventuallyEq
    (unit_equation_ratio_height_le.mono fun x hx => by simp only [hx, EtaleCoordinateChart.section_value_chart_coordinate_spec_map]), hasFDerivAt_pi.2 fun i =>
    ((differentiable_section_value_near_zero _ determinant_product_equations_of_fintype (by
      simpa only [z0, Affine.spec_map_comp_3,
        Category.assoc] using (section_value_base_change_1 h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (unit_equation_ratio_height_le.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype, mulVec, dotProduct, EtaleCoordinateChart.exists_torsion_scalar_translate]

theorem EtaleCoordinateChart.exists_additive_base_change (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ variety_base_change A σ, AbelianExponentialMap C.chart_coordinate_section u ∧
    DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ variety_base_change A σ)
      (L : E →L[ℂ] Fin n → ℂ), PointedSectionMap w → HasFDerivAt (fun z l =>
        sectionValue_1 (w z).point_morphism C.U (C.chart_coordinate_section l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, sum_range_double_even_odd⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = Complex.spec_over_map o ≫ C.θ := sum_range_double_even_odd ▸ C.gauge_eq_exp_sq_dist
  obtain ⟨e₀, a1, a2, a3⟩ := exists_centered_analytic_chart (n := n) o
  have exi_122 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have evr_100 : e₀.symm 0 = o := by rw [← exi_122, e₀.left_inv a1]
  obtain ⟨e, e1, e2, spe_100⟩ : ∃ e : OpenPartialHomeomorph (Complex.specOver_1 F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (Complex.spec_over_map w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = Complex.spec_over_map (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (Complex.open_embedding_spec_over_map C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (Complex.open_embedding_spec_over_map C.θ), fun _ =>
        rfl⟩
  have ana_103 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : Complex.specOver_1 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      Complex.spec_over_map (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (Complex.spec_over_map (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z int_109 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      Complex.exists_local_spec_factor C.θ h (congrArg Complex.underlying_spec_morphism (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((int_109 (g (C.exists_torsion_scalar_translate l))).div ((int_109 f).pow (k (C.exists_torsion_scalar_translate l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.exists_torsion_scalar_translate l)))).congr ?_
    filter_upwards [(int_109 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : AnalyticGroupChart e := ⟨e1, by rw [ho, e2, exi_122], by
    simp only [spe_100, Complex.product_map_factorization]
    refine ana_103 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← Complex.product_map_factorization, Prod.fst_zero, Prod.snd_zero, evr_100, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := Complex.compact_complex_points_of_proper (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := Complex.surjective_pow_and_differentiable_hom A
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, u4⟩ := exists_uniformization_of_divisible_chart hc hd
  have scaled_product_le : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [mul_106]; exact (a3 a).differentiableAt)
      ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ Complex.underlying_spec_morphism (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ Complex.underlying_spec_morphism (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => sectionValue_1 (Complex.underlying_spec_morphism (u x).toMul) W s) z :=
          fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := Complex.exists_affine_point_factorization (u z).toMul
    have height_aeval_le : ∀ᶠ x in 𝓝 0, Complex.underlying_spec_morphism (u (z + x)).toMul = Affine.spec_map_1
      (productMap w (e₀.symm (k x))).toRingHom ≫
        Complex.underlying_spec_morphism ((Complex.spec_over_map includeLeft ≫ κ) *
          (Complex.spec_over_map includeRight ≫ C.θ)) := shifted_commutator_sandwich_eq_zero.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, spe_100, Complex.product_map_factorization]; rfl
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ :=
      differentiable_section_value_near_zero (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (scaled_product_le b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← height_aeval_le.self_of_nhds, add_zero]; exact hz) s
    have tendsto_padic_of_pow_dvd_sub : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendsto_padic_of_pow_dvd_sub.eventually (height_aeval_le.and bracket_quadratic_form_le)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ definable_formula_exists_arrays)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendsto_padic_of_pow_dvd_sub.eventually height_aeval_le).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (sectionValue_1 · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : variety_base_change A σ => ⊤ ≤ P.point_morphism ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.point_morphism_factorization σ ▸ (section_value_base_change_1 C.le _).1)
  · refine (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.add_const fun l => o (C.exists_torsion_scalar_translate l)).congr_of_eventuallyEq ?_
    filter_upwards [shifted_commutator_sandwich_eq_zero, (mul_106 ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.continuousAt.tendsto :).eventually
      (exi_122 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [spe_100] at h1
    refine (congrArg (fun P => sectionValue_1 (Complex.underlying_spec_morphism P) C.U (C.chart_coordinate_section l))
      h1).trans ((C.section_value_chart_coordinate_spec_map _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := C.exists_common_number_field hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, map_zeta_ratio_inv_action x⟩
    have four_tuple_coordinates : ∀ᶠ x in 𝓝 0, (w x).point_morphism_1 = Complex.spec_over_map (Z' x) ≫ C.θ :=
      unit_equation_ratio_height_le.mono fun x hx => Over.OverMorphism.ext hx
    have h_loc_6351 : Z' 0 = o := sum_range_double_even_odd ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (four_tuple_coordinates.mono fun x hx => hx.symm) ?_
      rw [ho, ← h_loc_6351]
      exact ((Complex.continuous_spec_over_comp C.θ).tendsto _).comp
        (Complex.tendsto_iff_forall_eval.2 fun a => (determinant_product_equations_of_fintype a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.exists_torsion_scalar_translate l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [unit_equation_ratio_height_le, four_tuple_coordinates] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, EtaleCoordinateChart.section_value_chart_coordinate_spec_map]
      rfl

end

theorem is_unit_det_and_inverse_mul_vec {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem exponential_kernel_span {t : Fin (variety_complexity A) →
    Γ(A.X.left, V)} {u : (Fin (variety_complexity A) → ℂ) →+ variety_base_change A σ}
    (h : AbelianExponentialMap t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (variety_complexity A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (variety_complexity A) → ℂ) →+ variety_base_change A τ, AbelianExponentialMap t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ variety_base_change A σ)
      (M : E →L[ℂ] Fin (variety_complexity A) → ℂ), PointedSectionMap w → HasFDerivAt (fun z i =>
        sectionValue_1 (w z).point_morphism V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := exists_etale_chart_of_complexity A
  have h0 := C.zero_point_preimage_top_iff.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.det_fderiv_quotient h0 t
  obtain ⟨L, M, l1, exists_square_decomposition_of_quartic, exi_119⟩ := hc σ _ u (pointed_section_of_abelian_exponential h)
  obtain rfl := h.deriv.unique exists_square_decomposition_of_quartic
  obtain ⟨c1, c2⟩ := is_unit_det_and_inverse_mul_vec exi_119
  obtain ⟨u₀, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := C.exists_additive_base_change σ
  have e := scaled_product_le_scaled_sq _ u L (pointed_section_of_abelian_exponential h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((exi_119 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (exi_119 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (exi_119 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.exists_additive_base_change τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := hc τ _ _ ((pointed_section_of_abelian_exponential v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l =>
      sectionValue_1 (v z).point_morphism C.U (C.chart_coordinate_section l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.integral_of_derivation_valuation_bounds W s).1.preimage N.continuous,
        (v1.integral_of_derivation_valuation_bounds W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.zero_point_preimage_top_iff.2 h0, dot_product_singleton_words.congr_fderiv (ContinuousLinearMap.ext
        fun x => ?_)⟩
    rw [ad_cube_apply_eq_ad_apply, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := hc σ _ w hw
    rw [scaled_product_le_scaled_sq E w L' hw m1, e, hM.unique dot_product_singleton_words, c2, ad_cube_apply_eq_ad_apply, (inv σ _).1]

end ExplicitBounds_1.AbelianVariety_1

end

namespace ExplicitBounds_1.AbelianVariety_1

open Filter Topology CategoryTheory AlgebraicGeometry Limits ExplicitBounds_1.AbelianVariety_1.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem nonempty_local_expansion_coordinates : exists_faltings_data := fun _ X => by
  obtain ⟨C⟩ := exists_etale_chart_of_complexity X
  exact ⟨⟨C.U, C.chart_coordinate_section, fun σ => (C.exists_additive_base_change σ).imp fun _ h => h.1⟩⟩

theorem topological_submodule_condition : faltings_coordinate_condition :=
  fun _ _ _ _ _ _ h => (exponential_kernel_span h).1

end ExplicitBounds_1.AbelianVariety_1

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group} [NumberField K]

theorem arithmetic_geometry_principle_1 : nsmul_surjective_and_card_ker := by
  exact nsmul_surjective_and_kernel_card nonempty_local_expansion_coordinates topological_submodule_condition

end ExplicitBounds_1.AbelianVariety_1

end

namespace ExplicitBounds_1.AbelianVariety_1

open Filter Topology CategoryTheory AlgebraicGeometry Limits ExplicitBounds_1.AbelianVariety_1.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem finite_index_theorem_1 : dedekind_growth_condition_2 :=
  fun _ _ _ _ _ τ _ h => (exponential_kernel_span h).2.1 τ

end ExplicitBounds_1.AbelianVariety_1

end
