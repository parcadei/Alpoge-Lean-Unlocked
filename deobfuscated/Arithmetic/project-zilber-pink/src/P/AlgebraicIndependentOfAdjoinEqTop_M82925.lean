import P.ExistsColumnChoiceForDetProduct_M32811
import P.DifferentialHeightData_M88368

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

abbrev int_104 (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem sum_smul_derivation_apply_4 {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem exists_extended_coordinate_derivations {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : int_104 n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : int_104 n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := exists_large_orbit_image_subset.residue_derivation_compatible.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := exists_large_orbit_image_subset.exists_linear_combination_witness (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    exists_large_orbit_image_subset.residue_derivation_compatible.hypersurface_bound_of_jacobian (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((sum_smul_derivation_apply_4 _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (sum_smul_derivation_apply_4 _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, sum_smul_derivation_apply_4, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem derivation_det_transformation {F : Type} [Field F] {n : ℕ} (D : int_104 n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (sum_smul_derivation_apply_4 ..)))

theorem exists_prime_factor_with_prescribed_valuation (T : CompatibleLevelOperators) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.ideal_tuple_condition j f ∧ T.ideal_tuple_condition j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.mem_range_iff_exists_quotient _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.mem_range_iff_exists_quotient _).2 ⟨j, _, _, ideal_tuple_condition_action p, ideal_tuple_condition_action q, by rw [e, map_div₀, ext_apply_inclusion, ext_apply_inclusion]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨j, _, _, ideal_tuple_condition_action (g := g⁻¹) p, ideal_tuple_condition_action (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, ext_apply_inclusion, ext_apply_inclusion]; exact congrArg₂ (T.ι · / T.ι ·) (action_inv_apply g f) (action_inv_apply g f')))⟩

theorem measure_compatibility_of_chart_gluing (T : CompatibleLevelOperators) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.compact_chart_density_gluing t' = T.ext (T.ρ g).toRingEquiv (T.compact_chart_density_gluing t₀)) : T.measure_compatibility := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => ideal_tuple_condition_action, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := exists_prime_factor_with_prescribed_valuation T g
  obtain ⟨c, q⟩ := derivation_det_transformation T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [compact_chart_density_gluing, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem map_mem_valuation_subring_of_integral {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization}

theorem scalar_tower_polynomial_comparison (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action _, m.map_zeta_ratio_inv_action _, rfl⟩

theorem nonsingular_differential_frame_exists (m : T.PadicComplexRealization) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := commutator_eq_pairing_smul.exists_algebraic_specialization_unit T
  obtain ⟨I, n, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  refine (scalar_tower_polynomial_comparison I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [compact_chart_density_gluing, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ local_inclusion_injective] at this
  simp [this]

namespace commutator_eq_pairing_smul
variable (h : commutator_eq_pairing_smul m)
abbrev characteristic_locus := FractionRing h.LieRepresentationData
abbrev matrix_family_bilinear_form : h.LieRepresentationData →+* h.characteristic_locus := algebraMap _ _
abbrev Gen_100 (j : ℕ) (f : h.LieRepresentationData) : Prop := SurjectiveParabolicLieEndomorphism j (h.map_eval_rename_1 · f)

theorem generated_in_degree_mul {j j' f f'} (a : h.Gen_100 j f) (b : h.Gen_100 j' f') : h.Gen_100 (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem eval_renamed_homogeneous_polynomial (f : T.R) (x : T.X) : h.map_eval_rename_1 x (algebraMap T.R h.LieRepresentationData f) = T.ev x f :=
  h.eval_algebra_map f x

theorem generated_in_degree_of_ideal_mem {j f} (a : T.ideal_tuple_condition j f) : h.Gen_100 j (algebraMap T.R h.LieRepresentationData f) := fun s x => by
  simpa only [eval_renamed_homogeneous_polynomial] using a s x

theorem algebra_map_injective_1 : Function.Injective (algebraMap T.R h.LieRepresentationData) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def twisted_mul_iterate : Subfield h.characteristic_locus where
  carrier := {a | ∃ j f g, h.Gen_100 j f ∧ h.Gen_100 j g ∧ a = h.matrix_family_bilinear_form f / h.matrix_family_bilinear_form g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.generated_in_degree_mul a a', h.generated_in_degree_mul b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.matrix_family_bilinear_form g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.matrix_family_bilinear_form g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.generated_in_degree_mul a b' s x, h.generated_in_degree_mul b a' s x, mul_add],
      h.generated_in_degree_mul b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def mul_vec_mem_ideal : T.Ω →+* h.characteristic_locus := IsFractionRing.lift (g := h.matrix_family_bilinear_form.comp (algebraMap T.R h.LieRepresentationData)) 
  ((IsFractionRing.injective h.LieRepresentationData h.characteristic_locus).comp h.algebra_map_injective_1)

theorem bilinear_form_algebra_map (f : T.R) : h.mul_vec_mem_ideal (T.ι f) = h.matrix_family_bilinear_form (algebraMap T.R h.LieRepresentationData f) :=
  IsFractionRing.lift_algebraMap _ f

theorem mul_vec_mem_residue (a : T.F) : h.mul_vec_mem_ideal (T.φ a) ∈ h.twisted_mul_iterate :=
  let ⟨j, _, _, p, q, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.generated_in_degree_of_ideal_mem p, h.generated_in_degree_of_ideal_mem q, (congrArg h.mul_vec_mem_ideal e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.bilinear_form_algebra_map _) (h.bilinear_form_algebra_map _)))⟩

instance : Algebra T.F h.twisted_mul_iterate := ((h.mul_vec_mem_ideal.comp T.φ).codRestrict h.twisted_mul_iterate h.mul_vec_mem_residue).toAlgebra

theorem definable_parametric_polynomial : Algebra.IsAlgebraic T.F h.twisted_mul_iterate := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.recursive_weight_bound
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.characteristic_locus →+* K), ∀ f, κ (h.matrix_family_bilinear_form f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.LieRepresentationData.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.mul_vec_mem_ideal.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.bilinear_form_algebra_map _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ local_inclusion_injective).2 T.denominator_ne_zero_and_spec.1))))
  have k : ∀ f, h.Gen_100 j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => dist_le_of_observable_family_close.T.is_integral_of_mem_all_valuation_subrings_1 fun U u => by
    have := map_mem_valuation_subring_of_integral ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨l, _, _, recursive_coeff_mem_1 r l, one_mul l ▸ total_degree_pow_le_of_mul_le T.denominator_ne_zero_and_spec.2 l, rfl⟩
      have : κ (h.mul_vec_mem_ideal (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, bilinear_form_algebra_map, bilinear_form_algebra_map, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.twisted_mul_iterate.subtype, fun _ => rfl⟩ : h.twisted_mul_iterate →ₐ[T.F] K) (κ.comp h.twisted_mul_iterate.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.matrix_family_bilinear_form f / h.matrix_family_bilinear_form g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem is_transcendence_basis_sum_elim : ∃ D : int_104 T.n h.twisted_mul_iterate, ∀ a x, D a (algebraMap T.F h.twisted_mul_iterate x) = algebraMap T.F h.twisted_mul_iterate (T.d a x) :=
  have := h.definable_parametric_polynomial
  have := T.φ.charZero
  (nonsingular_differential_frame_exists m).elim (exists_extended_coordinate_derivations T.d)

attribute [local instance] Polynomial.algebra in
theorem rel_index_bound_and_finite_cover (f : h.LieRepresentationData) : ∃ (N : ℕ) (g : ℕ → h.LieRepresentationData), (∀ j, h.Gen_100 j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, lift_compatibility_of_intertwining⟩ := h.recursive_weight_bound
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.recursive_weight_bound : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (lift_compatibility_of_intertwining f).2.1, Subtype.ext ((lift_compatibility_of_intertwining f).2.2.trans (map_sum h.LieRepresentationData.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem algebraic_independent_of_adjoin_eq_top (s : Set h.LieRepresentationData) (i : LinearIndepOn Alg_100 id s) : LinearIndepOn ℂ (fun f x => h.map_eval_rename_1 x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff Alg_100 _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.algebraic_dependence_over_tower _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.NumberFieldGenerationBounds, (∀ B, A ≤ B → B ∈ h.NumberFieldGenerationBounds) ∧ (∀ B ∈ h.NumberFieldGenerationBounds, A ⊓ B ∈ h.NumberFieldGenerationBounds) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.NumberFieldGenerationBounds := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def exists_ring_maps_with_nilpotent_images : CompatibleLevelOperators where
  X := T.X
  R := h.LieRepresentationData
  ev := h.map_eval_rename_1
  transfer_invariant_valuation_predicate := h.rel_index_bound_and_finite_cover
  ind := h.algebraic_independent_of_adjoin_eq_top
  Ω := h.characteristic_locus
  F := h.twisted_mul_iterate
  φ := h.twisted_mul_iterate.subtype
  mem_range_iff_exists_quotient a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  adjoint_commutator_estimate := T.adjoint_commutator_estimate
  ρ := MulSemiringAction.toAlgAut T.G Alg_100 h.LieRepresentationData
  eval_smul_transform g f x := (h.eval_chart_coordinate g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.NumberFieldGenerationBounds
  up := h.up
  exists_finite_valuation_neighborhood f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.is_transcendence_basis_sum_elim.choose
  ν := algebraMap T.R _ T.ν
  denominator_ne_zero_and_spec := ⟨(map_ne_zero_iff _ h.algebra_map_injective_1).2 T.denominator_ne_zero_and_spec.1, h.generated_in_degree_of_ideal_mem T.denominator_ne_zero_and_spec.2⟩
  h := Units.map (algebraMap T.F h.twisted_mul_iterate).toMonoidHom T.h

theorem differential_determinant_base_change (t : Fin T.n → T.F) : (of fun a b => h.is_transcendence_basis_sum_elim.choose a (algebraMap T.F h.twisted_mul_iterate (t b))).det =
    algebraMap T.F h.twisted_mul_iterate (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.is_transcendence_basis_sum_elim.choose_spec a (t b))).trans ((algebraMap T.F h.twisted_mul_iterate).map_det _).symm

theorem chart_gluing_naturality (t : Fin T.n → T.F) (t' : Fin T.n → h.twisted_mul_iterate) (e : ∀ b, (t' b).1 = h.mul_vec_mem_ideal (T.φ (t b))) : h.exists_ring_maps_with_nilpotent_images.compact_chart_density_gluing t' = h.mul_vec_mem_ideal (T.compact_chart_density_gluing t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.twisted_mul_iterate (t b) := funext fun b => Subtype.ext (e b)
  show h.matrix_family_bilinear_form (algebraMap T.R _ T.ν) * (algebraMap T.F h.twisted_mul_iterate T.h * (of fun a b => h.is_transcendence_basis_sum_elim.choose a (algebraMap T.F h.twisted_mul_iterate (t b))).det ^ T.k).1 = _
  rw [differential_determinant_base_change, ← map_pow, ← map_mul (algebraMap T.F h.twisted_mul_iterate), compact_chart_density_gluing, map_mul h.mul_vec_mem_ideal, bilinear_form_algebra_map]
  rfl

theorem action_invariant_after_base_change (g : T.G) (f : T.R) : g • algebraMap T.R h.LieRepresentationData f = algebraMap T.R h.LieRepresentationData (T.ρ g f) :=
  Subtype.ext (h.smul_algebra_map g f)

theorem analytic_growth_of_local_bounds (c : T.measure_compatibility) : h.exists_ring_maps_with_nilpotent_images.measure_compatibility := by
  obtain ⟨t, n⟩ := nonsingular_differential_frame_exists m
  refine measure_compatibility_of_chart_gluing h.exists_ring_maps_with_nilpotent_images (fun b => algebraMap T.F h.twisted_mul_iterate (t b)) ((h.differential_determinant_base_change t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.exists_ring_maps_with_nilpotent_images.ext (h.exists_ring_maps_with_nilpotent_images.ρ g).toRingEquiv (h.mul_vec_mem_ideal a) = h.mul_vec_mem_ideal (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.exists_ring_maps_with_nilpotent_images.ext (h.exists_ring_maps_with_nilpotent_images.ρ g).toRingEquiv).toRingHom.comp h.mul_vec_mem_ideal)
      (g := h.mul_vec_mem_ideal.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.bilinear_form_algebra_map f)).trans ((ext_apply_inclusion (T := h.exists_ring_maps_with_nilpotent_images) _ _).trans (congrArg h.matrix_family_bilinear_form (h.action_invariant_after_base_change g f)))).trans
          ((congrArg h.mul_vec_mem_ideal (ext_apply_inclusion _ f)).trans (h.bilinear_form_algebra_map _)).symm)
  obtain ⟨π, p⟩ := exists_prime_factor_with_prescribed_valuation T g
  exact (h.chart_gluing_naturality (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.mul_vec_mem_ideal (p _).symm))).trans
    ((congrArg h.mul_vec_mem_ideal ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.chart_gluing_naturality t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[Alg_100] h.LieRepresentationData := IsScalarTower.toAlgHom Alg_100 T.R h.LieRepresentationData

theorem scalar_eq_zero_of_tangent_relation (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.DifferentialTaylorMap x t₀ t τ) :
    ∃! τ, h.exists_ring_maps_with_nilpotent_images.DifferentialTaylorMap x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.LieRepresentationData := (faithfulSMul_iff_algebraMap_injective ..).2 h.algebra_map_injective_1
  obtain ⟨ψ, p, q⟩ := exists_simple_root_generator (σ := Fin T.n) (fun f => (a f).trans (h.eval_renamed_homogeneous_polynomial f x).symm) (h.exists_column_choice_for_det_product x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap Alg_100 T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.eval_renamed_homogeneous_polynomial _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.eval_renamed_homogeneous_polynomial _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.eval_renamed_homogeneous_polynomial f x),
    b'.trans (congrArg _ (h.eval_renamed_homogeneous_polynomial _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.eval_renamed_homogeneous_polynomial _ x))⟩)⟩ a') f

theorem torsion_membership_iff {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.exists_ring_maps_with_nilpotent_images.exists_base_coordinates_of_galois_stable_line A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.action_invariant_after_base_change g f)).trans h.algebra_map_injective_1.eq_iff

def dyadic_quadratic_valuation_bound : h.exists_ring_maps_with_nilpotent_images.PadicComplexRealization where
  κ := m.κ
  z i := h.r (m.z i)
  map_zeta_ratio_inv_action i := h.generated_in_degree_of_ideal_mem (m.map_zeta_ratio_inv_action i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.exists_common_coordinate_indexing⟩
  full f := by
    have e : Algebra.adjoin Alg_100 (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin Alg_100 (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.invariant_mem_algebra_map_range fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.torsion_membership_iff.1
      (t.symm.subst (motive := (· ∈ h.exists_ring_maps_with_nilpotent_images.exists_base_coordinates_of_galois_stable_line m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.exists_ring_maps_with_nilpotent_images.exists_base_coordinates_of_galois_stable_line m.Γ)) (h.torsion_membership_iff.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.eval_renamed_homogeneous_polynomial f x').symm.trans ((k _ (h.torsion_membership_iff.2 fun g b => c g (l b))).trans (h.eval_renamed_homogeneous_polynomial f x))
    exact ⟨g, h.coefficient_property_of_finite_expansion o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  common_positive_degree := m.common_positive_degree
  homogeneous_system_of_integral_extension w := (exists_congr fun x => Eq.congr_right (funext fun i => h.eval_renamed_homogeneous_polynomial _ x)).trans ((m.homogeneous_system_of_integral_extension w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.algebra_map_injective_1).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := scalar_tower_polynomial_comparison (m := m) I
    have := congrArg h.mul_vec_mem_ideal (m.jac I t k)
    rw [map_mul, map_pow, bilinear_form_algebra_map, bilinear_form_algebra_map, ← h.chart_gluing_naturality t t' fun b => (e b).trans (by rw [k, map_div₀, bilinear_form_algebra_map, bilinear_form_algebra_map]; rfl)] at this
    exact this
  lift_period_matrix I := h.torsion_membership_iff.2 (m.lift_period_matrix I)
  scalar_eq_zero_of_tangent_relation x := (m.scalar_eq_zero_of_tangent_relation x).imp fun I k => ⟨((congrArg (h.map_eval_rename_1 x) (map_mul h.r _ _).symm).trans (h.eval_renamed_homogeneous_polynomial _ x)).trans_ne k.1, h.scalar_eq_zero_of_tangent_relation x _ _ k.2⟩
def ext : Ext m h.dyadic_quadratic_valuation_bound where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.eval_renamed_homogeneous_polynomial · y)⟩
  dyadic_quadratic_valuation_bound := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end commutator_eq_pairing_smul
end finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
