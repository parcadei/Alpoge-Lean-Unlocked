import P.WittCoordinateLift_M30652
import P.PolynomialExpressionBoundMapOfMonomial_M48035

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.valuation_polynomial_data_1.constantZero_1
open Set Function finite_scale_index.exists_large_orbit_image_subset Matrix
open Algebra (adjoin subset_adjoin)
variable {T : CompatibleLevelOperators}

scoped instance : Algebra Alg_100 T.Ω := (T.ι.comp (algebraMap Alg_100 T.R)).toAlgebra
scoped instance : IsScalarTower Alg_100 T.R T.Ω := .of_algebraMap_eq fun _ => rfl
scoped instance : CharZero T.Ω := charZero_of_injective_algebraMap (algebraMap Alg_100 T.Ω).injective
theorem local_inclusion_injective : Injective T.ι := IsFractionRing.injective _ _
theorem finite_place_approximation {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem total_degree_mul_le_of_add_le {j l : ℕ} {f g : T.R} (a : T.ideal_tuple_condition j f) (b : T.ideal_tuple_condition l g) : T.ideal_tuple_condition (j + l) (f * g) := fun s x => by
  have a : T.ev (s • x) f = _ := a s x
  have b : T.ev (s • x) g = _ := b s x
  simp only [map_mul, a, b]
  ring
theorem den (a : ℕ → T.F) (s : Finset ℕ) : ∃ j g, T.ideal_tuple_condition j g ∧ g ≠ 0 ∧ ∀ i ∈ s, ∃ f, T.ideal_tuple_condition j f ∧ T.φ (a i) * T.ι g = T.ι f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, fun _ _ => by simp, one_ne_zero, nofun⟩
  | insert i s _ ih =>
    obtain ⟨j, g, g1, symmetric_shear_conjugation, h⟩ := ih
    obtain ⟨l, f, g', f1, backward_orbit_level_compatibility, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨a i, rfl⟩
    by_cases z : g' = 0
    · exact ⟨j, g, g1, symmetric_shear_conjugation, (Finset.forall_mem_insert ..).2 ⟨⟨0, fun _ _ => by simp, by simp [e, z]⟩, h⟩⟩
    refine ⟨j + l, g * g', total_degree_mul_le_of_add_le g1 backward_orbit_level_compatibility, mul_ne_zero symmetric_shear_conjugation z, (Finset.forall_mem_insert ..).2 ⟨⟨g * f, total_degree_mul_le_of_add_le g1 f1, ?_⟩,
      fun i u => (h i u).elim fun f v => ⟨f * g', total_degree_mul_le_of_add_le v.1 backward_orbit_level_compatibility, by rw [map_mul, ← mul_assoc, v.2, map_mul]⟩⟩⟩
    rw [e, map_mul, map_mul, mul_left_comm, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 z)]
theorem symmetric_transform_components {z : T.R} (z0 : z ≠ 0) (map_zeta_ratio_inv_action : T.ideal_tuple_condition 1 z) : Injective (Polynomial.eval₂RingHom T.φ (T.ι z)) := by
  refine (injective_iff_map_eq_zero _).2 fun P h => Polynomial.ext fun i => by_contra fun n => ?_
  obtain ⟨j, g, g1, symmetric_shear_conjugation, u⟩ := den (fun i => P.coeff i) P.support
  choose! f f1 f2 using u
  have e : ∑ i ∈ P.support, f i * z ^ i = 0 := local_inclusion_injective (by
    rw [map_zero, ← zero_mul (T.ι g), ← h, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i u => by rw [map_mul, map_pow, ← f2 i u, mul_right_comm])
  have m := Polynomial.mem_support_iff.2 n
  refine mul_ne_zero ((map_ne_zero _).2 n) ((map_ne_zero_iff _ local_inclusion_injective).2 symmetric_shear_conjugation) ((f2 i m).trans ((map_eq_zero_iff _ local_inclusion_injective).2
    ((mul_eq_zero_iff_right (pow_ne_zero i z0)).1 (finite_place_approximation fun x => ?_))))
  have := Polynomial.eq_zero_of_infinite_isRoot (∑ i ∈ P.support, Polynomial.monomial i (T.ev x (f i * z ^ i)))
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => mul_left_cancel₀ (pow_ne_zero j v) (by
      rw [mul_zero, ← map_zero (T.ev (Units.mk0 s v • x)), ← e, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i u => ?_
      have a : T.ev _ (f i) = _ := f1 i u (Units.mk0 s v) x
      have b : T.ev _ z = _ := map_zeta_ratio_inv_action (Units.mk0 s v) x
      simp only [map_mul, map_pow, a, b, Polynomial.eval_monomial, Units.val_mk0]
      ring))
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, m, -map_mul, -Polynomial.mem_support_iff] using
    congrArg (fun p : Polynomial ℂ => p.coeff i) this
theorem map_coefficients_of_algebra_compatibility {t : Fin T.n → T.F} (h : (of fun a b => T.d a (t b)).det ≠ 0) {D : T.Ω → T.Ω} (d : residue_derivation_compatible (RingHom.id _) D)
    (z : ∀ b, D (T.φ (t b)) = 0) (a : T.F) : D (T.φ a) = 0 := by
  let := T.φ.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff T.F _).1 fun l => ?_
  let e : Derivation ℤ T.F T.F := .mk' (AddMonoidHom.mk' (fun a => l (D (T.φ a))) fun a b => by
    rw [map_add, d.1, map_add]).toIntLinearMap fun a b => by
      show l (D (T.φ (a * b))) = a • l (D (T.φ b)) + b • l (D (T.φ a))
      rw [map_mul, d.2, map_add, ← map_smul, ← map_smul, mul_comm (D _)]
      rfl
  have s : ∀ y, e y = ∑ a, T.d.repr e a * T.d a y := fun y => by
    have := congrFun (map_sum Derivation.coeFnAddMonoidHom (fun a => T.d.repr e a • T.d a) Finset.univ) y
    rw [T.d.sum_repr, Finset.sum_apply] at this
    exact this
  have := eq_zero_of_vecMul_eq_zero h (v := T.d.repr e) (funext fun b => (s (t b)).symm.trans
    ((congrArg l (z b)).trans (map_zero l)))
  exact (s a).trans (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_left (congrFun this a) _)
theorem derivation_algebraic_eq_zero_2 {D : T.Ω → T.Ω} (d : residue_derivation_compatible (RingHom.id _) D) (c : Alg_100) : D (algebraMap Alg_100 T.Ω c) = 0 :=
  d.hypersurface_bound_of_jacobian (A := ℤ) injective_id (fun a => by
    obtain ⟨ψ, e⟩ := d.hom
    rw [← (e _).2]
    simp) (((IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2 (Algebra.IsAlgebraic.isAlgebraic c)).algHom
      (algebraMap Alg_100 T.Ω).toIntAlgHom)

theorem exists_chart_for_parameter_fiber (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (h : m.z (I 0) * m.J I ≠ 0) : ∃ D : Fin (T.n + 1) → T.Ω → T.Ω,
    (∀ b, residue_derivation_compatible (RingHom.id _) (D b)) ∧ (∀ b c, D b (T.ι (m.z (I c))) = if c = b then 1 else 0) ∧
    (∀ b j, ∃ r ∈ adjoin Alg_100 (range m.z), T.ι (m.z (I 0) * m.J I) * D b (T.ι (m.z j)) = T.ι r) ∧
    ∀ D', residue_derivation_compatible (RingHom.id _) D' → (∀ c, D' (T.ι (m.z (I c))) = 0) → ∀ j, D' (T.ι (m.z j)) = 0 := by
  classical
  have z0 := (map_ne_zero_iff _ local_inclusion_injective).2 (left_ne_zero_of_mul h)
  choose u hu using fun j => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action j, m.map_zeta_ratio_inv_action (I 0), rfl⟩
  have u1 : ∀ j, T.ι (m.z j) = T.φ (u j) * T.ι (m.z (I 0)) := fun j => by rw [hu, div_mul_cancel₀ _ z0]
  have u0 : u (I 0) = 1 := T.φ.injective (by rw [hu, div_self z0, map_one])
  have derivation_coordinate_eq_sum := m.jac I (fun b => u (I b.succ)) fun _ => hu _
  obtain ⟨M, hM⟩ : ∃ M, M = of fun (a b : Fin T.n) => T.d a (u (I b.succ)) := ⟨_, rfl⟩
  have d0 : M.det ≠ 0 := fun z => right_ne_zero_of_mul h (local_inclusion_injective (by
    rw [derivation_coordinate_eq_sum, CompatibleLevelOperators.compact_chart_density_gluing, ← hM, z, zero_pow T.kpos.ne']; simp))
  have kl : ∀ D', residue_derivation_compatible (RingHom.id _) D' → (∀ c, D' (T.ι (m.z (I c))) = 0) → ∀ j, D' (T.ι (m.z j)) = 0 := fun D' d z j => by
    rw [u1, d.2, z, map_coefficients_of_algebra_compatibility (hM ▸ d0 :) d fun b => by simpa [d.2, z, z0] using (congrArg D' (u1 (I b.succ))).symm]
    simp
  have ex : ∀ (c : Fin T.n → T.F) (e : T.Ω), ∃ D, residue_derivation_compatible (RingHom.id _) D ∧
      ∀ j, D (T.ι (m.z j)) = T.φ (c ⬝ᵥ M⁻¹ *ᵥ fun a => T.d a (u j)) + T.φ (u j) * e := fun c e => by
    obtain ⟨ψ, p⟩ := residue_derivation_compatible.hom (i := T.φ) (δ := fun y => T.φ ((c ᵥ* M⁻¹) ⬝ᵥ fun a => T.d a y) / T.ι (m.z (I 0)))
      ⟨fun _ _ => by simp [dotProduct, mul_add, Finset.sum_add_distrib, add_div], fun _ _ => by
        simp only [dotProduct, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm (_ : T.F),
          ← Finset.mul_sum, map_add, map_mul]
        ring⟩
    obtain ⟨D, d1, d2⟩ := exists_linear_combination_witness (symmetric_transform_components (left_ne_zero_of_mul h) (m.map_zeta_ratio_inv_action _))
      (Polynomial.eval₂RingHom ψ (.inl (T.ι (m.z (I 0))) + .inr e)) fun P =>
        (Polynomial.hom_eval₂ P ψ (TrivSqZeroExt.fstHom T.Ω T.Ω T.Ω).toRingHom _).trans
          (congrArg₂ (P.eval₂ · ·) (RingHom.ext fun a => (p a).1) (by simp))
    refine ⟨D, d1, fun j => ?_⟩
    have := d2 (.C (u j) * .X)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, ← u1] at this
    rw [this, dotProduct_mulVec]
    simp [p, z0, add_comm]
  have v : ∀ c : Fin T.n, (M⁻¹ *ᵥ fun a => T.d a (u (I c.succ))) = Pi.single c 1 := fun c => funext fun b => by
    rw [Pi.single_apply, ← one_apply, ← nonsing_inv_mul M d0.isUnit, hM]
    rfl
  have r1 : ∀ b j, ∃ r, T.ι r = T.ι (m.J I) * T.φ ((M⁻¹ *ᵥ fun a => T.d a (u j)) b) := fun b j => by
    have e : update I b.succ j 0 = I 0 := update_of_ne (Fin.succ_ne_zero b).symm _ _
    have deriv_eq_sub_base_value := m.jac (update I b.succ j) (fun c => u (update I b.succ j c.succ)) fun _ => by rw [hu, e]
    rw [CompatibleLevelOperators.compact_chart_density_gluing, e, show (of fun a c : Fin T.n => T.d a (u (update I b.succ j c.succ))) = M.updateCol b fun a => T.d a (u j) from
      Matrix.ext fun a c => by
        simp only [hM, updateCol_apply, of_apply, update_apply, Fin.succ_inj]
        split_ifs <;> rfl, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ d0.isUnit] at deriv_eq_sub_base_value
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 T.kpos
    refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow T.kpos ?_
    convert isIntegral_algebraMap (A := T.Ω) (x := m.J I ^ k * m.J (update I b.succ j))
    rw [map_mul, map_pow, deriv_eq_sub_base_value, mul_pow, congrArg (T.ι (m.J I) ^ ·) hk, pow_succ, mul_assoc, congrArg (· * _) derivation_coordinate_eq_sum, CompatibleLevelOperators.compact_chart_density_gluing, ← hM]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, map_mul, map_pow, mul_assoc]
  choose r hr using r1
  choose D d1 d2 using ex
  let c : Fin (T.n + 1) → Fin T.n → T.F := Fin.cons (fun b => -u (I b.succ)) fun b => Pi.single b 1
  let e : Fin (T.n + 1) → T.Ω := Fin.cons 1 0
  have d3 : ∀ b a, D (c b) (e b) (T.ι (m.z (I a))) = if a = b then 1 else 0 := fun b a => by
    rw [d2]
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [c, e, u0, v, Pi.single_apply, ← Pi.zero_def, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, apply_ite T.φ, eq_comm]
  refine ⟨fun b => D (c b) (e b), fun b => d1 _ _, d3, fun b j => ?_, kl⟩
  obtain ⟨s, hs⟩ : ∃ s, T.ι (m.z (I 0) * m.J I) * D (c b) (e b) (T.ι (m.z j)) = T.ι s := by
    rw [d2]
    cases b using Fin.cases with
    | zero =>
      refine ⟨m.J I * m.z j - ∑ a, m.z (I a.succ) * r a j, ?_⟩
      rw [map_sub, map_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib, mul_add, dotProduct, map_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
      · simp only [c, Fin.cons_zero, map_mul, map_neg, hr, u1 (I a.succ)]
        ring
      · simp only [e, Fin.cons_zero, map_mul, u1 j]
        ring
    | succ b => exact ⟨m.z (I 0) * r b j, by simp [c, e, hr, mul_assoc]⟩
  refine ⟨s, (m.full s).1 fun g w => local_inclusion_injective ?_, hs⟩
  let E := T.ext (T.ρ g).toRingEquiv
  have e1 : ∀ f, E (T.ι f) = T.ι (T.ρ g f) := fun f => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f
  have e2 : ∀ i, T.ρ g (m.z i) = m.z i := fun i => (m.full _).2 (subset_adjoin ⟨i, rfl⟩) g w
  have spe_100 : ∀ i, E.symm (T.ι (m.z i)) = T.ι (m.z i) := fun i => E.symm_apply_eq.2 (by rw [e1, e2])
  have := kl (fun a => E (D (c b) (e b) (E.symm a)) - D (c b) (e b) a) ⟨fun _ _ => by simp only [map_add, (d1 _ _).1]; ring,
    fun _ _ => by
      simp only [map_add, map_mul, (d1 _ _).2, RingHom.id_apply, E.apply_symm_apply]
      ring⟩ (fun a => by simp only [spe_100, d3]; split_ifs <;> simp) j
  simp only [spe_100, sub_eq_zero] at this
  rw [← e1, ← hs, map_mul E, this, e1, map_mul (T.ρ g), e2, m.lift_period_matrix I g w]

end finite_scale_index.valuation_polynomial_data_1.constantZero_1
