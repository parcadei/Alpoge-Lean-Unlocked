import P.MapAbelianVarietyPointsInjective_M36826
import P.ExistsBihomogeneousCoordinates_M19950
import P.SectionValueEqRestriction_M28098
import P.MemPeriodLatticeIffExistsVector_M46002

section

open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : padic_galois_group}
  {e : rational_alg_closure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (period_coordinate_space (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))}

structure ConjugatePeriodLattices (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (period_coordinate_space (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))) :
      Prop where
  sg : is_period_matrix Ω
  exists_kernel_vector_or_bounded_multiplier : is_full_lattice Λ
  le : K ≤ period_lattice_1 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ period_lattice_1 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  integral_of_derivation_valuation_bounds : ∀ x, ∃ q : (Fin g → ℂ) → paired_residue_indices (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (theta_period_value 4 Ω a b)) = c • q z

def period_action_compatibility (Ω : Matrix (Fin g) (Fin g) ℂ) (j : period_coordinate_space (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → paired_residue_indices (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → period_vector Ω a' = z → ∃ c : ℂ,
      (fun b => σ (theta_period_value 4 Ω a b)) = c • q z

structure PeriodActionCompatibility (Ω : Matrix (Fin g) (Fin g) ℂ) (j : period_coordinate_space (Fin g) →+ A)
    (φ : fixing_subgroup_1 (e '' M) →* Module.End ℤ A) : Prop where
  sg : is_period_matrix Ω
  ker : j.ker ≤ period_lattice_1 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ period_lattice_1 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset rational_alg_closure, ∀ σ : fixing_subgroup_1 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  integral_of_derivation_valuation_bounds : ∀ σ, period_action_compatibility Ω j σ.1 (φ σ)

structure MatrixQuotientAction {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    rational_alg_closure) (θ : matrix_parameter_space n → rational_alg_closure)
    (Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, period_operator_condition E θ g.1 N U ∧ ∀ a : matrix_parameter_space n,
    N • a ∈ prime_matrix_lattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset rational_alg_closure, ∀ g : number_field_extension_data_1 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

end

section

section
open ExplicitBounds_1.AbelianVariety_1
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Filter Topology CategoryTheory AlgebraicGeometry ExplicitBounds_1.AbelianVariety_1.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_period_uniformization {F : Type} [Field F] {n : ℕ} {A : ProperIntegralVariety F}
    (C : EtaleCoordinateChart A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ variety_base_change A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).point_morphism ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).point_morphism ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => sectionValue_1 (u x).point_morphism W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, sum_range_double_even_odd⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = AbelianVariety_1.Complex.spec_over_map o ≫ C.θ := by
    rw [sum_range_double_even_odd, AbelianVariety_1.Complex.spec_over_map_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := exists_centered_analytic_chart (n := n) o
  have exi_122 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have evr_100 : e₀.symm 0 = o := by rw [← exi_122, e₀.left_inv a1]
  obtain ⟨e, e1, e2, spe_100⟩ :
    ∃ e : OpenPartialHomeomorph (AbelianVariety_1.Complex.specOver_1 F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (AbelianVariety_1.Complex.spec_over_map w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = AbelianVariety_1.Complex.spec_over_map (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (AbelianVariety_1.Complex.open_embedding_spec_over_map C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (AbelianVariety_1.Complex.open_embedding_spec_over_map
        C.θ), fun _ => rfl⟩
  have ana_103 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : AbelianVariety_1.Complex.specOver_1 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      AbelianVariety_1.Complex.spec_over_map (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (AbelianVariety_1.Complex.spec_over_map (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z int_109 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      AbelianVariety_1.Complex.exists_local_spec_factor C.θ h
      (congrArg AbelianVariety_1.Complex.underlying_spec_morphism (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((int_109 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((int_109 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(int_109 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : AnalyticGroupChart e := ⟨e1, by rw [ho, e2, exi_122], by
    simp only [spe_100, AbelianVariety_1.Complex.product_map_factorization]
    refine ana_103 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← AbelianVariety_1.Complex.product_map_factorization, Prod.fst_zero, Prod.snd_zero, evr_100, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := AbelianVariety_1.Complex.compact_complex_points_of_proper (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := AbelianVariety_1.Complex.surjective_pow_and_differentiable_hom A
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, -⟩ := exists_uniformization_of_divisible_chart hc hd
  have scaled_product_le : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [mul_106]; exact (a3 a).differentiableAt)
      ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ AbelianVariety_1.Complex.underlying_spec_morphism (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ AbelianVariety_1.Complex.underlying_spec_morphism (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          sectionValue_1 (AbelianVariety_1.Complex.underlying_spec_morphism (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := AbelianVariety_1.Complex.exists_affine_point_factorization (u z).toMul
    have height_aeval_le : ∀ᶠ x in 𝓝 0, AbelianVariety_1.Complex.underlying_spec_morphism (u (z + x)).toMul = Affine.spec_map_1
      (productMap w (e₀.symm (k x))).toRingHom ≫
        AbelianVariety_1.Complex.underlying_spec_morphism ((AbelianVariety_1.Complex.spec_over_map includeLeft ≫ κ) *
          (AbelianVariety_1.Complex.spec_over_map includeRight ≫ C.θ)) := shifted_commutator_sandwich_eq_zero.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, spe_100, AbelianVariety_1.Complex.product_map_factorization]; rfl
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
  exact ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, key⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

end

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : padic_galois_group}
  {e : rational_alg_closure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (period_coordinate_space (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem closed_projective_family_action {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : ClosedProjectiveFamily x) (ρ : fixing_subgroup_1 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : projective_group_realization
      (RingHom.id k) x) :
    ∃ (A : ProperIntegralVariety F) (c : AffineCoordinateCover A.X J) (Θ : variety_base_change A i ≃+ G), ∀ P,
      c.has_point_coordinates P.point_morphism (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → fixing_subgroup_1 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have cont_diff_at_smul_fderiv_apply : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have exists_uniform_adjoint_residual_bound : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := cont_diff_at_smul_fderiv_apply (f g.symm) a
    obtain ⟨v, -, wed_100⟩ := cont_diff_at_smul_fderiv_apply (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← wed_100]
    exact (g.apply_symm_apply _).symm.trans this
  have sum_mul_map_sub_sum : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := cont_diff_at_smul_fderiv_apply (f g) (ρ (f g.symm) a)
      rwa [exists_uniform_adjoint_residual_bound] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    exists_point_coordinate_equiv (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := integral_finite_type_tensor X X
  obtain ⟨_, _⟩ := integral_finite_type_tensor (X ⊗ X) X
  have exi_136 : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      point_family_condition ((·.left) '' (Set.univ : Set (spec_over_field i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact finite_type_point_range _ T
  have exists_bounded_block_normal_form := galois_equivariant_coordinate_descent (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact sum_mul_map_sub_sum g a.1
    · exact sum_mul_map_sub_sum g a.2, by
    simpa only [← map_sub] using (sum_mul_map_sub_sum g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := morphism_of_local_coordinates c (exi_136 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_subtraction_coordinates h₁ ![fst X X, snd X X] exists_bounded_block_normal_form P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := cont_diff_at_smul_fderiv_apply (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      AffineCoordinateCover.has_point_coordinates.ten_variable_degree_induction c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.represents_iff_exists_unit_smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := subtraction_morphism_on_points θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => hom_ext_of_points (exi_136 X) fun P _ => e P) fun f g e =>
      hom_ext_of_points (exi_136 _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem exists_proper_variety_uniformization {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : ProjectiveLatticeEmbedding_1 (RingHom.id ℂ) Λ X) :
    ∃ (A : ProperIntegralVariety ℂ) (c : AffineCoordinateCover A.X J) (u : E →+ variety_base_change A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.has_point_coordinates (u z).point_morphism (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    closed_projective_family_action (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.exists_smul_of_homogeneous_relations hy fun p d hp k => H p fun a c =>
        (eval_two_smul_of_is_homogeneous hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, shifted_commutator_sandwich_eq_zero⟩, b, d, mul_106⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.exists_torsion_point_product_ne_zero ⟨_, c, shifted_commutator_sandwich_eq_zero⟩ ⟨_, d, mul_106⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h.exists_bihomogeneous_coordinates (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := projection_eq_of_bracket_eq_zero fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.represents_iff_exists_unit_smul.2 ⟨Units.mk0 d d0, e⟩

theorem period_lattice_condition_of_matrix (h : is_period_matrix Ω) (k : ∀ a, period_vector Ω a ∈ Λ ↔
    a ∈ period_lattice_1 g) : is_full_lattice Λ := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := mem_period_lattice_iff_exists_vector_2.1 ((k a).1 hz)
    have e' : ‖period_lattice_vector l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (mem_period_lattice_iff_exists_vector_2.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [period_lattice_vector, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [period_lattice_vector, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_conjugate_period_lattices (h : is_period_matrix Ω) (σ : RingAut ℂ) :
    ∃ Λ G, ConjugatePeriodLattices Ω σ Λ (period_lattice_1 g) G := by
  obtain ⟨Λ, k, integer_matrix_certificate_spec⟩ := exists_theta_projective_lattice_embedding h
  obtain ⟨A, c, u₀, u1, rfl, triple_sub_one_mul_eq_zero⟩ := exists_proper_variety_uniformization integer_matrix_certificate_spec
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨n, ⟨C⟩⟩ := exists_affine_etale_chart A
  obtain ⟨u, hu, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_period_uniformization C (σ : ℂ →+* ℂ)
  let m := variety_base_change.map_abelian_variety_points A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := map_abelian_variety_points_injective A _ rfl
  have dot_product_singleton_words : Function.Surjective m := fun Q =>
    ⟨variety_base_change.map_abelian_variety_points A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      variety_base_change.ext (by
      change spec_map_2 _ ≫ spec_map_2 _ ≫ Q.point_morphism = Q.point_morphism
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (surjective_nsmul_of_lattice_quotient hu shifted_commutator_sandwich_eq_zero mul_106 two_ne_zero).2
    have b := (surjective_nsmul_of_lattice_quotient (u := m.comp u₀) (dot_product_singleton_words.comp u1)
      (km ▸ (period_lattice_condition_of_matrix h k).1)
      (km ▸ (period_lattice_condition_of_matrix h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : period_coordinate_space (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((dot_product_singleton_words.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.exists_factorial_coordinates (u x).point_morphism
  refine ⟨fun z b => sectionValue_1 (u z).point_morphism (c.U j) (c.t j b), ?_⟩
  filter_upwards [(ad_mul_vec_eq_inclusion_mul_ad_mul_projection x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).point_morphism = spec_map_2 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).point_morphism :=
    congrArg variety_base_change.point_morphism e
  have := (e' ▸ (triple_sub_one_mul_eq_zero (P a)).map c (σ : ℂ →+* ℂ)).exists_chart_for_parameter_fiber c j
  rw [h.theta_eq_phase_smul, ← hP]
  generalize complex_phase _ = t
  refine ⟨σ t * σ (theta_term 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

end

end
